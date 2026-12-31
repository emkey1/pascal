#include "Pascal/semantic.h"
#include "backend_ast/builtin.h"

#include "core/globals.h"
#include "core/type_registry.h"
#include "ast/closure_registry.h"
#include "core/utils.h"
#include "symbol/symbol.h"
#include "compiler/compiler.h"
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <strings.h>

static PSCAL_THREAD_LOCAL AST *gProgramRoot = NULL;
/* The program being desugared (gProgramRoot is set only afterwards). */
static PSCAL_THREAD_LOCAL AST *gDesugarRoot = NULL;
/* The program being lowered (gProgramRoot is set once lowering is done). */
static PSCAL_THREAD_LOCAL ClosureCaptureRegistry gClosureRegistry;
static PSCAL_THREAD_LOCAL bool gRegistryInitialized = false;
typedef enum {
    THROW_MODE_RETURN,
    THROW_MODE_TRY_BREAK,
    THROW_MODE_PROPAGATE_PENDING
} ThrowDesugarMode;

static AST *desugarNode(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode);
static AST *resolveTypeAliasLocal(AST *type_node);
static AST *findRecordMethod(AST *recordType, const char *name);
static void appendStatementsFromBlock(AST *target, AST *block);

static int nodeLine(AST *node) {
    if (!node || astNoRoomFor(node)) {
        return 0;
    }
    if (node->token) {
        return node->token->line;
    }
    if (node->left) {
        int line = nodeLine(node->left);
        if (line > 0) {
            return line;
        }
    }
    if (node->right) {
        int line = nodeLine(node->right);
        if (line > 0) {
            return line;
        }
    }
    if (node->extra) {
        int line = nodeLine(node->extra);
        if (line > 0) {
            return line;
        }
    }
    for (int i = 0; i < node->child_count; i++) {
        int line = nodeLine(node->children[i]);
        if (line > 0) {
            return line;
        }
    }
    return 0;
}

static AST *getDeclsCompound(AST *node) {
    if (!node) {
        return NULL;
    }

    AST *block = NULL;
    if (node->type == AST_PROGRAM || node->type == AST_MODULE) {
        block = node->right;
    } else if (node->type == AST_BLOCK) {
        block = node;
    }

    if (!block || block->child_count <= 0 || !block->children) {
        return NULL;
    }

    AST *decls = block->children[0];
    if (decls && decls->type == AST_COMPOUND) {
        return decls;
    }
    return NULL;
}

static AST *cloneTypeForVar(VarType type, AST *typeDef, int line) {
    if (typeDef) {
        return copyAST(typeDef);
    }

    const char *name = builtinPascalTypeName(type);

    if (name) {
        Token *tok = newToken(TOKEN_IDENTIFIER, name, line, 0);
        AST *typeNode = newASTNode(AST_TYPE_IDENTIFIER, tok);
        setTypeAST(typeNode, type);
        return typeNode;
    }

    if (type == TYPE_POINTER) {
        AST *ptrNode = newASTNode(AST_POINTER_TYPE, NULL);
        setTypeAST(ptrNode, TYPE_POINTER);
        Token *tok = newToken(TOKEN_IDENTIFIER, "byte", line, 0);
        AST *base = newASTNode(AST_TYPE_IDENTIFIER, tok);
        setTypeAST(base, TYPE_BYTE);
        setRight(ptrNode, base);
        return ptrNode;
    }

    if (type == TYPE_SET) {
        AST *setNode = newASTNode(AST_ARRAY_TYPE, NULL); /* as the parser's `set of` */
        setTypeAST(setNode, TYPE_SET);
        setRight(setNode, cloneTypeForVar(TYPE_INTEGER, NULL, line));
        return setNode;
    }

    return NULL;
}

static AST *createBooleanLiteral(bool value, int line) {
    Token *tok = newToken(value ? TOKEN_TRUE : TOKEN_FALSE, value ? "true" : "false", line, 0);
    AST *node = newASTNode(AST_BOOLEAN, tok);
    node->i_val = value ? 1 : 0;
    setTypeAST(node, TYPE_BOOLEAN);
    return node;
}

static AST *createNumberLiteral(long long value, VarType type, int line) {
    char buf[32];
    snprintf(buf, sizeof(buf), "%lld", value);
    Token *tok = newToken(TOKEN_INTEGER_CONST, buf, line, 0);
    AST *node = newASTNode(AST_NUMBER, tok);
    node->i_val = (int)value;
    setTypeAST(node, type);
    return node;
}

static AST *createStringLiteral(const char *value, VarType type, int line) {
    Token *tok = newToken(TOKEN_STRING_CONST, value ? value : "", line, 0);
    AST *node = newASTNode(AST_STRING, tok);
    setTypeAST(node, type);
    return node;
}

static AST *createNilLiteral(VarType type, int line) {
    Token *tok = newToken(TOKEN_NIL, "nil", line, 0);
    AST *node = newASTNode(AST_NIL, tok);
    setTypeAST(node, type);
    return node;
}

static AST *createVarRef(const char *name, VarType type, AST *typeDef, int line) {
    Token *tok = newToken(TOKEN_IDENTIFIER, name, line, 0);
    AST *var = newASTNode(AST_VARIABLE, tok);
    setTypeAST(var, type);
    if (typeDef) {
        var->type_def = copyAST(typeDef);
    }
    return var;
}

static AST *createAssignment(AST *lhs, AST *rhs, int line) {
    Token *tok = newToken(TOKEN_ASSIGN, ":=", line, 0);
    AST *assign = newASTNode(AST_ASSIGN, tok);
    setLeft(assign, lhs);
    setRight(assign, rhs);
    setTypeAST(assign, lhs ? lhs->var_type : TYPE_VOID);
    return assign;
}

/* ---- exception names ----
 *
 * PSCAL has no classes. An exception is a name from this list and a message:
 * `raise EConvertError.Create('x')` records the name, and `on E: T do` takes
 * the exception when T is its name or one of the names above it here. */
static const struct { const char *name; const char *parent; } kPasExceptions[] = {
    { "Exception", NULL },
    { "EAbort", "Exception" },
    { "EConvertError", "Exception" },
    { "EFormatError", "Exception" },
    { "EInOutError", "Exception" },
    { "EFileNotFoundException", "Exception" },
    { "EDirectoryNotFoundException", "Exception" },
    { "EOSError", "Exception" },
    { "EHeapMemoryError", "Exception" },
    { "EOutOfMemory", "EHeapMemoryError" },
    { "EInvalidPointer", "EHeapMemoryError" },
    { "EExternal", "Exception" },
    { "EIntError", "EExternal" },
    { "EDivByZero", "EIntError" },
    { "ERangeError", "EIntError" },
    { "EIntOverflow", "EIntError" },
    { "EMathError", "EExternal" },
    { "EInvalidOp", "EMathError" },
    { "EZeroDivide", "EMathError" },
    { "EOverflow", "EMathError" },
    { "EUnderflow", "EMathError" },
    { "EAccessViolation", "EExternal" },
    { "EStackOverflow", "EExternal" },
    { "EControlC", "EExternal" },
    { "EInvalidCast", "Exception" },
    { "EVariantError", "Exception" },
    { "EAssertionFailed", "Exception" },
    { "EAbstractError", "Exception" },
    { "EArgumentException", "Exception" },
    { "EArgumentOutOfRangeException", "EArgumentException" },
    { "EArgumentNilException", "EArgumentException" },
    { "ENotSupportedException", "Exception" },
    { "ENotImplemented", "Exception" },
    { "EInvalidOperation", "Exception" },
    { "EListError", "Exception" },
    { "EStringListError", "EListError" },
    { "EStreamError", "Exception" },
    { "EFCreateError", "EStreamError" },
    { "EFOpenError", "EStreamError" },
    { "EReadError", "EStreamError" },
    { "EWriteError", "EStreamError" },
};
#define PAS_EXCEPTION_COUNT (sizeof(kPasExceptions) / sizeof(kPasExceptions[0]))

static int pasExceptionIndex(const char *name) {
    if (!name) return -1;
    for (size_t i = 0; i < PAS_EXCEPTION_COUNT; i++) {
        if (strcasecmp(kPasExceptions[i].name, name) == 0) return (int)i;
    }
    return -1;
}

const char *pascalExceptionCanonicalName(const char *name) {
    int i = pasExceptionIndex(name);
    return i < 0 ? NULL : kPasExceptions[i].name;
}

static bool pasExceptionIsA(int index, int ancestor) {
    while (index >= 0) {
        if (index == ancestor) return true;
        index = pasExceptionIndex(kPasExceptions[index].parent);
    }
    return false;
}

static AST *createBinary(TokenType op, const char *text, AST *lhs, AST *rhs, int line) {
    Token *tok = newToken(op, text, line, 0);
    AST *node = newASTNode(AST_BINARY_OP, tok);
    freeToken(tok);
    setLeft(node, lhs);
    setRight(node, rhs);
    setTypeAST(node, TYPE_BOOLEAN);
    return node;
}

/* The test a handler for `typeName` makes of the pending exception's name;
 * NULL when it takes every exception. */
static AST *createExceptionMatch(const char *typeName, int line) {
    int wanted = pasExceptionIndex(typeName);
    if (wanted < 0) {
        fprintf(stderr, "%s: Unknown exception type '%s' (PSCAL has no classes; use a standard name such as Exception or EConvertError).\n",
                pscalLineName(line), pscalPlainName(typeName ? typeName : "?"));
        pascal_semantic_error_count++;
        return NULL;
    }
    if (wanted == 0) {
        return NULL;
    }
    AST *test = NULL;
    for (size_t i = 0; i < PAS_EXCEPTION_COUNT; i++) {
        if (!pasExceptionIsA((int)i, wanted)) continue;
        AST *one = createBinary(TOKEN_EQUAL, "=",
                                createVarRef("__pas_exc_class", TYPE_STRING, NULL, line),
                                createStringLiteral(kPasExceptions[i].name, TYPE_STRING, line), line);
        test = test ? createBinary(TOKEN_OR, "or", test, one, line) : one;
    }
    return test;
}

/* Leaves for the innermost open try, in this routine or a caller: the VM
 * drops the frames in between and resumes at that try's __pas_try_enter,
 * which answers false this time. Whatever follows the call in the lowered
 * code (a break, a return) is only the fallback for a try whose record the
 * VM no longer has. */
static AST *createUnwindCall(int line) {
    Token *tok = newToken(TOKEN_IDENTIFIER, "__pas_raise_unwind", line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, tok);
    freeToken(tok);
    setTypeAST(call, TYPE_VOID);
    return call;
}

static AST *createThrowPendingBlock(AST *messageExpr, const char *className, int line) {
    AST *block = newASTNode(AST_COMPOUND, NULL);
    if (className) {
        addChild(block, createAssignment(createVarRef("__pas_exc_class", TYPE_STRING, NULL, line),
                                         createStringLiteral(className, TYPE_STRING, line), line));
    }
    addChild(block, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, line),
                                     messageExpr ? messageExpr : createStringLiteral("", TYPE_STRING, line),
                                     line));
    addChild(block, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, line),
                                     createBooleanLiteral(true, line),
                                     line));
    addChild(block, createUnwindCall(line));
    return block;
}

/* The hidden copies of the exception a handler is running for (see
 * desugarTryNode); NULL outside a handler. */
static PSCAL_THREAD_LOCAL const char *gHandlerMessageVar = NULL;
static PSCAL_THREAD_LOCAL const char *gHandlerClassVar = NULL;

static AST *rewriteExceptionMessageReferences(AST *node, const char *handlerName) {
    if (!node || astNoRoomFor(node) || !handlerName) {
        return node;
    }

    bool wantsMessage = node->type == AST_FIELD_ACCESS && node->token && node->token->value &&
                        strcasecmp(node->token->value, "Message") == 0;
    bool wantsClass = node->type == AST_FIELD_ACCESS && node->token && node->token->value &&
                      strcasecmp(node->token->value, "ClassName") == 0;
    /* E.ErrorCode: an EInOutError's I/O error number, from its class and
     * message; 0 for another class. */
    bool wantsCode = node->type == AST_FIELD_ACCESS && node->token && node->token->value &&
                     strcasecmp(node->token->value, "ErrorCode") == 0;
    if (wantsCode && node->left && node->left->type == AST_VARIABLE &&
        node->left->token && node->left->token->value &&
        strcasecmp(node->left->token->value, handlerName) == 0) {
        int line = nodeLine(node);
        Token *t = newToken(TOKEN_IDENTIFIER, "__pas_exc_errorcode", line, 0);
        AST *call = newASTNode(AST_PROCEDURE_CALL, t);
        freeToken(t);
        addChild(call, createVarRef(gHandlerClassVar ? gHandlerClassVar : "__pas_exc_class", TYPE_STRING, NULL, line));
        addChild(call, createVarRef(gHandlerMessageVar ? gHandlerMessageVar : "__pas_exc_message", TYPE_STRING, NULL, line));
        setTypeAST(call, TYPE_INT32);
        freeAST(node);
        return call;
    }
    if ((wantsMessage || wantsClass) &&
        node->left &&
        node->left->type == AST_VARIABLE &&
        node->left->token && node->left->token->value &&
        strcasecmp(node->left->token->value, handlerName) == 0) {
        int line = nodeLine(node);
        const char *var = wantsClass ? (gHandlerClassVar ? gHandlerClassVar : "__pas_exc_class")
                                     : (gHandlerMessageVar ? gHandlerMessageVar : "__pas_exc_message");
        AST *replacement = createVarRef(var, TYPE_STRING, NULL, line);
        freeAST(node);
        return replacement;
    }

    if (node->left) {
        AST *newLeft = rewriteExceptionMessageReferences(node->left, handlerName);
        if (newLeft != node->left) {
            setLeft(node, newLeft);
        }
    }
    if (node->right) {
        AST *newRight = rewriteExceptionMessageReferences(node->right, handlerName);
        if (newRight != node->right) {
            setRight(node, newRight);
        }
    }
    if (node->extra) {
        AST *newExtra = rewriteExceptionMessageReferences(node->extra, handlerName);
        if (newExtra != node->extra) {
            setExtra(node, newExtra);
        }
    }
    for (int i = 0; i < node->child_count; i++) {
        AST *child = node->children[i];
        if (!child) {
            continue;
        }
        AST *newChild = rewriteExceptionMessageReferences(child, handlerName);
        if (newChild != child) {
            astPutChild(node, i, newChild);
            if (newChild) {
                newChild->parent = node;
            }
        }
    }

    return node;
}

static void appendStatementsFromBlock(AST *target, AST *block) {
    if (!target || !block) {
        return;
    }

    if (block->type == AST_COMPOUND) {
        for (int i = 0; i < block->child_count; i++) {
            AST *child = block->children[i];
            if (!child) {
                continue;
            }
            block->children[i] = NULL;
            addChild(target, child);
        }
        block->child_count = 0;
        freeAST(block);
    } else {
        addChild(target, block);
    }
}

static bool astContainsExceptions(AST *node) {
    if (!node || astNoRoomFor(node)) {
        return false;
    }
    if (node->type == AST_TRY || node->type == AST_THROW) {
        return true;
    }
    if (astContainsExceptions(node->left)) {
        return true;
    }
    if (astContainsExceptions(node->right)) {
        return true;
    }
    if (astContainsExceptions(node->extra)) {
        return true;
    }
    for (int i = 0; i < node->child_count; i++) {
        if (astContainsExceptions(node->children[i])) {
            return true;
        }
    }
    return false;
}

static AST *createDefaultReturnValue(VarType type, AST *typeDef, int line) {
    switch (type) {
        case TYPE_BOOLEAN:
            return createBooleanLiteral(false, line);
        case TYPE_INT8:
        case TYPE_UINT8:
        case TYPE_INT16:
        case TYPE_UINT16:
        case TYPE_INT32:
        case TYPE_UINT32:
        case TYPE_INT64:
        case TYPE_UINT64:
        case TYPE_BYTE:
        case TYPE_WORD:
        case TYPE_DOUBLE:
        case TYPE_LONG_DOUBLE:
        case TYPE_FLOAT:
        case TYPE_ENUM:
        case TYPE_CHAR:
        case TYPE_WIDECHAR:
            return createNumberLiteral(0, type, line);
        case TYPE_STRING:
        case TYPE_UNICODE_STRING:
            return createStringLiteral("", type, line);
        case TYPE_VOID:
            return NULL;
        default:
            return createNilLiteral(typeDef ? typeDef->var_type : type, line);
    }
}

/* The name a field or method would have for `node`, which the parser may have taken for something else of that name; NULL
 * for `ua.name`, which is neither. */
static const char *memberName(const AST *node) {
    const Token *token = node->token;
    if (!token || !token->value || (token->display && strchr(token->display, '.'))) return NULL;
    return pscalPlainName(token->value);
}

/* `node` is a field or method after all. */
static void becomeMember(AST *node) {
    const char *name = memberName(node);
    if (!name || strcmp(name, node->token->value) == 0) return;
    char *value = strdup(name);
    if (!value) return;
    free(node->token->value);
    node->token->value = value;
    node->token->length = strlen(value);
}

static AST *findRecordFieldDecl(AST *recordType, const char *name);
static AST *withTargetDeclaredType(AST *target, int depth);
static AST *resolveRecordTypeForWithTarget(AST *target);
static bool pasDeclInside(AST *decl, AST *routine);

static AST *withLookupDecl(AST *e) {
    return findStaticDeclarationInAST(e->token->value, e, gProgramRoot ? gProgramRoot : gDesugarRoot);
}

static bool withNameIs(const AST *e, const char *name) {
    return e && e->type == AST_VARIABLE && e->token && e->token->value && strcasecmp(e->token->value, name) == 0;
}

/* What a routine is called where it is declared: `add` for TList.add. */
static const char *routineOwnName(const AST *routine) {
    const char *name = routine->token ? routine->token->value : NULL;
    const char *dot = name ? strrchr(name, '.') : NULL;
    return dot ? dot + 1 : name;
}

/* The record whose method `routine` is, NULL when it is none. */
static AST *methodRecordType(const AST *routine) {
    const char *name = routine->token ? routine->token->value : NULL;
    const char *dot = name ? strrchr(name, '.') : NULL;
    char typeName[256];
    if (!dot || dot == name || !dot[1] || (size_t)(dot - name) >= sizeof(typeName)) return NULL;
    snprintf(typeName, sizeof(typeName), "%.*s", (int)(dot - name), name);
    AST *type = resolveTypeAliasLocal(lookupType(typeName));
    if (type && type->type == AST_TYPE_DECL && type->left) type = resolveTypeAliasLocal(type->left);
    return type && type->type == AST_RECORD_TYPE ? type : NULL;
}

static bool typeAsField(AST *expr);
static void pasRewriteMethodBody(AST *routine);

/* The field or method that the bare name `e` is: of a with around it that is
 * still to be rewritten, or of the record in whose method it stands. NULL
 * when it is neither. */
static AST *memberInScope(AST *e) {
    const char *name = memberName(e);
    bool ownRoutine = true;
    if (e->left || !name) return NULL;
    for (AST *at = e; at->parent; at = at->parent) {
        AST *up = at->parent, *record = NULL;
        if (up->type == AST_WITH && up->right == at && ownRoutine) {
            typeAsField(up->left);
            record = resolveRecordTypeForWithTarget(up->left);
        } else if (up->type == AST_PROCEDURE_DECL || up->type == AST_FUNCTION_DECL) {
            if (pasDeclInside(withLookupDecl(e), up)) return NULL;
            record = methodRecordType(up);
            if (record && strcasecmp(routineOwnName(up), name) == 0) return NULL; /* its result */
            ownRoutine = false;
        }
        AST *member = findRecordFieldDecl(record, name);
        if (!member) member = findRecordMethod(record, name);
        if (member) return member;
    }
    return NULL;
}

/* Gives `expr`, a name or what is reached from one, the type it has when the
 * name is such a field; true when it is. The field hides a variable or
 * function of the same name, whose type `expr` may have now. */
static bool typeAsField(AST *expr) {
    AST *base = expr;
    while (base && (base->type == AST_FIELD_ACCESS || base->type == AST_ARRAY_ACCESS || base->type == AST_DEREFERENCE)) {
        base = base->left;
    }
    if (!base || (base->type != AST_VARIABLE && (base->type != AST_PROCEDURE_CALL || (base->child_count > 0 && !base->bare_name)))) return false;
    AST *field = memberInScope(base);
    if (!field || field->type != AST_VAR_DECL) return false;
    for (AST *up = expr; up != base; up = up->left) up->type_def = NULL;
    base->type_def = field->right;
    setTypeAST(base, field->var_type);
    if (expr != base) {
        expr->type_def = withTargetDeclaredType(expr, 0);
        setTypeAST(expr, TYPE_VOID);
    }
    return true;
}

static AST *withResolvedType(AST *type) {
    AST *t = resolveTypeAliasLocal(type);
    if (t && t->type == AST_TYPE_DECL && t->left) t = resolveTypeAliasLocal(t->left);
    return t;
}

/* The type of what `e` gives when it calls a function: `f(x)`, a bare `f`, a
 * method `r.f(x)`, a call through a variable. NULL when it calls none; a
 * function's own name in its body, not called, is its result. */
static AST *withCallResult(AST *e) {
    if (!e) return NULL;
    const char *name = e->token ? e->token->value : NULL;
    AST *decl = NULL;
    if (e->type == AST_PROCEDURE_CALL && !name) {
        AST *type = withResolvedType(withTargetDeclaredType(e->left, 0));
        return type && type->type == AST_PROC_PTR_TYPE ? type->right : NULL;
    }
    if (!name || (e->type != AST_PROCEDURE_CALL && e->type != AST_FIELD_ACCESS && e->type != AST_VARIABLE)) return NULL;
    if (e->left) {
        AST *record = withResolvedType(withTargetDeclaredType(e->left, 0));
        decl = findRecordFieldDecl(record, memberName(e));
        if (!decl) decl = findRecordMethod(record, memberName(e));
    } else {
        decl = memberInScope(e);
        if (!decl) decl = withLookupDecl(e);
        if (!decl && e->type == AST_PROCEDURE_CALL) {
            Symbol *sym = resolveProcedureSymbolInScope(name, e, gProgramRoot ? gProgramRoot : gDesugarRoot);
            decl = sym ? sym->type_def : NULL;
        }
    }
    if (decl && decl->type == AST_VAR_DECL && e->type == AST_PROCEDURE_CALL && !e->bare_name) {
        AST *type = withResolvedType(decl->right);
        return type && type->type == AST_PROC_PTR_TYPE ? type->right : NULL;
    }
    if (!decl || decl->type != AST_FUNCTION_DECL) return NULL;
    for (AST *up = e->type == AST_VARIABLE ? e->parent : NULL; up; up = up->parent) {
        if (up == decl) return NULL;
    }
    return decl->right;
}

/* The declared type of a `with` target that the type pass has not reached
 * yet: a variable, `Result`, p^, r.f, a[i] and what a function gives. */
static AST *withTargetDeclaredType(AST *target, int depth) {
    if (!target || astNoRoomFor(target) || depth > 16) return NULL;
    if (target->type_def) return target->type_def;
    switch (target->type) {
        case AST_VARIABLE: {
            if (!target->token || !target->token->value) return NULL;
            AST *decl = memberInScope(target);
            if (!decl) decl = withLookupDecl(target);
            if (decl && (decl->type == AST_VAR_DECL || decl->type == AST_FUNCTION_DECL)) return decl->right;
            Symbol *ofUnit = decl ? NULL : lookupGlobalSymbol(target->token->value);
            if (ofUnit && ofUnit->type_def) return ofUnit->type_def;
            for (AST *up = target->parent; up; up = up->parent) {
                if (up->type == AST_FUNCTION_DECL && up->token && up->token->value &&
                    (withNameIs(target, "result") || withNameIs(target, routineOwnName(up)))) return up->right;
                if ((up->type == AST_FUNCTION_DECL || up->type == AST_PROCEDURE_DECL) && withNameIs(target, "self")) {
                    AST *record = methodRecordType(up);
                    if (record) return record;
                }
            }
            return NULL;
        }
        case AST_DEREFERENCE: {
            AST *pt = resolveTypeAliasLocal(withTargetDeclaredType(target->left, depth + 1));
            if (pt && pt->type == AST_POINTER_TYPE) return pt->right;
            /* `(i as TRec)^`: an interface assertion gives a pointer to the
             * record but carries the record type itself. */
            if (target->left && target->left->type == AST_TYPE_ASSERT && pt) {
                AST *rt = pt;
                if (rt->type == AST_TYPE_DECL && rt->left) rt = resolveTypeAliasLocal(rt->left);
                if (rt && rt->type == AST_RECORD_TYPE) return pt;
            }
            return NULL;
        }
        case AST_FIELD_ACCESS: {
            AST *rt = withTargetDeclaredType(target->left, depth + 1);
            if (!rt || !target->token || !target->token->value) return NULL;
            AST *field = findRecordFieldDecl(rt, target->token->value);
            return field ? field->right : withCallResult(target);
        }
        case AST_ARRAY_ACCESS: {
            /* a[i, j] and a[i][j], whether a's rows are a type of their own or not */
            AST *base = target;
            int indexes = 0;
            for (; base && base->type == AST_ARRAY_ACCESS; base = base->left) indexes += base->child_count;
            AST *at = withResolvedType(withTargetDeclaredType(base, depth + 1));
            while (at && at->type == AST_ARRAY_TYPE) {
                indexes -= at->child_count > 0 ? at->child_count : 1;
                if (indexes <= 0) return indexes == 0 ? at->right : NULL;
                at = withResolvedType(at->right);
            }
            return NULL;
        }
        case AST_PROCEDURE_CALL: {
            /* what the function gives, or `PRec(p)`, a cast */
            AST *result = withCallResult(target);
            if (result || target->left || target->child_count != 1 || !target->token || !target->token->value) return result;
            return lookupType(target->token->value);
        }
        default:
            return NULL;
    }
}

static AST *resolveRecordTypeForWithTarget(AST *target) {
    if (!target) {
        return NULL;
    }

    AST *typeNode = target->type_def;
    if (!typeNode) {
        typeNode = withTargetDeclaredType(target, 0);
    }
    if (!typeNode && target->var_type == TYPE_RECORD) {
        typeNode = target;
    }
    if (!typeNode) {
        return NULL;
    }

    AST *resolved = resolveTypeAliasLocal(typeNode);
    if (resolved && resolved->type == AST_TYPE_DECL && resolved->left) {
        resolved = resolveTypeAliasLocal(resolved->left);
    }
    return resolved;
}

static AST *findRecordFieldDecl(AST *recordType, const char *name) {
    AST *resolved = name ? resolveTypeAliasLocal(recordType) : NULL;
    while (resolved && resolved->type == AST_TYPE_DECL && resolved->left) {
        resolved = resolveTypeAliasLocal(resolved->left);
    }

    while (resolved && resolved->type == AST_RECORD_TYPE) {
        for (int i = 0; i < resolved->child_count; i++) {
            AST *child = resolved->children[i];
            if (!child || child->type != AST_VAR_DECL) {
                continue;
            }
            for (int j = 0; j < child->child_count; j++) {
                AST *field = child->children[j];
                if (!field || !field->token || !field->token->value) {
                    continue;
                }
                if (strcasecmp(field->token->value, name) == 0) {
                    return child;
                }
            }
        }

        AST *parentType = resolveTypeAliasLocal(resolved->extra);
        if (!parentType || parentType == resolved) {
            break;
        }
        resolved = parentType;
    }

    return NULL;
}

/* A name the parser took for a procedure's, so it put its address there. */
static AST *withoutGuess(AST *address) {
    AST *name = address->left;
    address->left = NULL;
    name->parent = address->parent;
    freeAST(address);
    return name;
}

/* The bare name `node` as the field of `record` that it is. With arguments it
 * is a call through a field of a procedural type, and stays one. */
static AST *asField(AST *node, AST *recordType, AST *record) {
    AST *field = findRecordFieldDecl(recordType, memberName(node));
    AST *type = resolveTypeAliasLocal(field->right);
    becomeMember(node);
    if (node->type == AST_PROCEDURE_CALL && !node->bare_name &&
        (node->child_count > 0 || (type && type->type == AST_PROC_PTR_TYPE))) {
        setLeft(node, record);
        return node;
    }
    AST *access = newASTNode(AST_FIELD_ACCESS, node->token);
    setLeft(access, record);
    setTypeAST(access, field->var_type);
    access->type_def = field->right;
    access->parent = node->parent;
    freeAST(node);
    /* What it is an operand of has the type of what the name was taken for. */
    for (AST *up = access->parent; up && (up->type == AST_UNARY_OP || up->type == AST_BINARY_OP); up = up->parent) {
        setTypeAST(up, TYPE_VOID);
        up->type_def = NULL;
    }
    return access;
}

/* The routine written in place of the expression `node`, or NULL: the parser gave it a name of its own and put it
 * among the declarations of the routine around it. */
static AST *anonymousRoutine(AST *node) {
    const char *name = node->type == AST_PROCEDURE_CALL && node->token ? node->token->value : NULL;
    if (!name || (strncmp(name, "__anon_", 7) != 0 && strncmp(name, "__spawn_anon_", 13) != 0)) return NULL;
    for (AST *up = node->parent; up; up = up->parent) {
        AST *block = up->type == AST_BLOCK ? up : NULL;
        AST *decls = block && block->child_count > 0 ? block->children[0] : NULL;
        for (int i = 0; decls && i < decls->child_count; i++) {
            AST *decl = decls->children[i];
            if (decl && (decl->type == AST_FUNCTION_DECL || decl->type == AST_PROCEDURE_DECL) && decl->token &&
                decl->token->value && strcmp(decl->token->value, name) == 0) return decl;
        }
    }
    return NULL;
}

/* Whether `name` is a parameter or a declaration of the anonymous routine itself, which hides the fields of a with
 * around it. */
static bool literalDeclares(const AST *literal, const char *name) {
    const AST *block = literal->type == AST_FUNCTION_DECL ? literal->extra : literal->right;
    const AST *lists[] = {literal, block && block->child_count > 0 ? block->children[0] : NULL};
    for (int l = 0; l < 2; l++) {
        for (int i = 0; lists[l] && i < lists[l]->child_count; i++) {
            const AST *decl = lists[l]->children[i];
            if (!decl) continue;
            if (decl->type != AST_VAR_DECL) {
                if (decl->token && decl->token->value && strcasecmp(decl->token->value, name) == 0) return true;
                continue;
            }
            for (int j = 0; j < decl->child_count; j++) {
                const AST *var = decl->children[j];
                if (var && var->token && var->token->value && strcasecmp(var->token->value, name) == 0) return true;
            }
        }
    }
    return false;
}

/* The anonymous routine whose body is being rewritten for a with around it. */
static PSCAL_THREAD_LOCAL AST *gWithLiteral = NULL;

static AST *rewriteWithFieldReferences(AST *node, AST *recordExpr, AST *recordType) {
    if (!node || astNoRoomFor(node)) {
        return NULL;
    }

    if (node->type == AST_FUNCTION_DECL || node->type == AST_PROCEDURE_DECL) {
        return node;
    }
    AST *literal = anonymousRoutine(node);
    if (literal) {
        AST **block = literal->type == AST_FUNCTION_DECL ? &literal->extra : &literal->right;
        AST *kept = gWithLiteral;
        gWithLiteral = literal;
        rewriteWithFieldReferences(*block, recordExpr, recordType);
        gWithLiteral = kept;
        return node;
    }
    if (gWithLiteral && node->token && node->token->value &&
        (node->type == AST_VARIABLE || (node->type == AST_PROCEDURE_CALL && !node->left)) &&
        literalDeclares(gWithLiteral, node->token->value)) {
        if (node->type == AST_VARIABLE) return node;
        for (int i = 0; i < node->child_count; i++) {
            node->children[i] = rewriteWithFieldReferences(node->children[i], recordExpr, recordType);
        }
        return node;
    }
    if (node->type == AST_ADDR_OF && node->bare_name && node->left && findRecordFieldDecl(recordType, memberName(node->left))) {
        node = withoutGuess(node);
    }

    if (node->type == AST_RECORD_LITERAL) { /* (x: a; y: b), where only the values are names of the program */
        for (int i = 0; i < node->child_count; i++) {
            AST *field = node->children[i];
            if (!field || !field->right) continue;
            AST *value = rewriteWithFieldReferences(field->right, recordExpr, recordType);
            if (value != field->right) setRight(field, value);
        }
        return node;
    }

    if (node->type == AST_PROCEDURE_CALL && !node->left && node->token && node->token->value) {
        /* The with's methods are its body's innermost scope, as its
         * fields are: they hide a routine of the same name, as in fpc. */
        if (findRecordMethod(recordType, memberName(node))) {
            becomeMember(node);
            setLeft(node, copyAST(recordExpr));
        } else if (findRecordFieldDecl(recordType, memberName(node))) {
            node = asField(node, recordType, copyAST(recordExpr));
            if (node->type == AST_FIELD_ACCESS) return node;
        }
    }

    if (node->type == AST_VARIABLE && node->token && node->token->value) {
        /* A with's fields are its body's innermost scope: a field hides a
         * parameter, a local or a global of the same name, as in fpc. */
        if (findRecordFieldDecl(recordType, memberName(node))) {
            return asField(node, recordType, copyAST(recordExpr));
        }
        /* A parameterless method named bare, as in `writeln(Describe)`:
         * a call on the with's target, like Add(5) as a statement. */
        if (findRecordMethod(recordType, memberName(node))) {
            becomeMember(node);
            AST *call = newASTNode(AST_PROCEDURE_CALL, node->token);
            setLeft(call, copyAST(recordExpr));
            call->parent = node->parent;
            freeAST(node);
            return call;
        }
    }

    if (node->type == AST_VAR_DECL) {
        if (node->left) {
            AST *newLeft = rewriteWithFieldReferences(node->left, recordExpr, recordType);
            if (newLeft != node->left) {
                setLeft(node, newLeft);
            }
        }
        return node;
    }

    if (node->type == AST_FOR_TO || node->type == AST_FOR_DOWNTO) {
        if (node->left) {
            AST *newLeft = rewriteWithFieldReferences(node->left, recordExpr, recordType);
            if (newLeft != node->left) {
                setLeft(node, newLeft);
            }
        }
        if (node->right) {
            AST *newRight = rewriteWithFieldReferences(node->right, recordExpr, recordType);
            if (newRight != node->right) {
                setRight(node, newRight);
            }
        }
        if (node->extra) {
            AST *newExtra = rewriteWithFieldReferences(node->extra, recordExpr, recordType);
            if (newExtra != node->extra) {
                setExtra(node, newExtra);
            }
        }
        return node;
    }

    if (node->left) {
        AST *newLeft = rewriteWithFieldReferences(node->left, recordExpr, recordType);
        if (newLeft != node->left) {
            setLeft(node, newLeft);
        }
    }
    if (node->right) {
        AST *newRight = rewriteWithFieldReferences(node->right, recordExpr, recordType);
        if (newRight != node->right) {
            setRight(node, newRight);
        }
    }
    if (node->extra) {
        AST *newExtra = rewriteWithFieldReferences(node->extra, recordExpr, recordType);
        if (newExtra != node->extra) {
            setExtra(node, newExtra);
        }
    }
    for (int i = 0; i < node->child_count; i++) {
        AST *child = node->children[i];
        if (!child) {
            continue;
        }
        AST *newChild = rewriteWithFieldReferences(child, recordExpr, recordType);
        if (newChild != child) {
            astPutChild(node, i, newChild);
            if (newChild) {
                newChild->parent = node;
            }
        }
    }

    return node;
}

/* A with target is worked out once, on entry: `with a[i] do i := i + 1` and
 * `with p^ do begin p := next; n := 0 end` go on with the element and the
 * record they started with. The body is rewritten to read the target again
 * at each field, so what may change on the way to it is held in a hidden
 * variable first: an index that is a variable or an arithmetic expression, a
 * pointer, what a function gives. `held := index` goes before the body, and
 * the target reads `a[held]`. Where the body may give a dynamic array on the
 * way another one, or another length, the element's address is held:
 * `held := @a[i]`, and the target reads `held^`. */
static PSCAL_THREAD_LOCAL int gWithHoldCounter = 0;

static AST *forInScopeDecls(AST *node);

static bool withIndexIsArithmetic(AST *e) {
    if (!e || astNoRoomFor(e)) return false;
    if (e->type == AST_NUMBER) return true;
    if (e->type == AST_VARIABLE) {
        if (!e->token || !e->token->value) return false;
        AST *type = typeAsField(e) ? e->type_def : NULL;
        if (!type) {
            AST *decl = withLookupDecl(e);
            if (!decl) return false;
            if (decl->type == AST_CONST_DECL) return true;
            if (decl->type != AST_VAR_DECL) return false;
            type = decl->right;
        }
        AST *t = resolveTypeAliasLocal(type);
        if (t && t->type == AST_TYPE_DECL && t->left) t = resolveTypeAliasLocal(t->left);
        VarType vt = t ? t->var_type : TYPE_UNKNOWN;
        return isIntegerFamilyType(vt);
    }
    if (e->type == AST_BINARY_OP && e->token) {
        TokenType op = e->token->type;
        if (op != TOKEN_PLUS && op != TOKEN_MINUS && op != TOKEN_MUL &&
            op != TOKEN_INT_DIV && op != TOKEN_MOD) return false;
        return withIndexIsArithmetic(e->left) && withIndexIsArithmetic(e->right);
    }
    return false;
}

static bool withIndexIsFixed(AST *e) {
    if (!e) return true;
    if (e->type == AST_NUMBER || e->type == AST_STRING) return true;
    if (e->type == AST_VARIABLE && e->token && e->token->value) {
        if (typeAsField(e)) return false;
        AST *decl = withLookupDecl(e);
        return !decl || (decl->type != AST_VAR_DECL && decl->type != AST_FUNCTION_DECL);
    }
    return false;
}

typedef struct {
    AST *with;   /* the statement */
    AST *body;
    AST *decls;  /* where the hidden variables are declared */
    AST *pre;    /* what goes before the body */
    AST *post;   /* and after it */
    int line;
    int level;   /* how many withs the body is in */
    int count;   /* how many values this one holds */
} WithHold;

static bool withSameType(AST *a, AST *b, int depth) {
    a = withResolvedType(a);
    b = withResolvedType(b);
    if (a == b) return a != NULL;
    if (!a || !b || a->type != b->type || a->var_type != b->var_type || depth > 4) return false;
    if (a->type == AST_POINTER_TYPE) return withSameType(a->right, b->right, depth + 1);
    return (a->type == AST_VARIABLE || a->type == AST_TYPE_IDENTIFIER || a->type == AST_TYPE_REFERENCE) &&
           !a->right && !b->right && a->token && b->token && a->token->value && b->token->value &&
           strcasecmp(a->token->value, b->token->value) == 0;
}

/* Holds *at, whose declared type is `type`, and leaves the hidden variable in
 * its place. A routine's withs of the same depth and type share one: it has
 * room for 255 variables. */
static bool withHold(AST **at, AST *type, WithHold *h) {
    AST *resolved = withResolvedType(type);
    VarType vt = resolved ? resolved->var_type : TYPE_VOID;
    if (vt == TYPE_VOID || vt == TYPE_UNKNOWN) return false;
    AST *value = *at, *parent = value->parent;
    char prefix[48], name[64] = "";
    snprintf(prefix, sizeof(prefix), "__with_held_%d_%d_", h->level, ++h->count);
    for (int i = 0; i < h->decls->child_count; i++) {
        AST *d = h->decls->children[i];
        AST *v = (d && d->type == AST_VAR_DECL && d->child_count == 1) ? d->children[0] : NULL;
        if (v && v->token && v->token->value && strncmp(v->token->value, prefix, strlen(prefix)) == 0 &&
            withSameType(d->right, type, 0)) {
            snprintf(name, sizeof(name), "%s", v->token->value);
            break;
        }
    }
    if (!name[0]) {
        snprintf(name, sizeof(name), "%s%d", prefix, ++gWithHoldCounter);
        AST *typeNode = copyAST(type);
        if (!typeNode) return false;
        AST *decl = newASTNode(AST_VAR_DECL, NULL);
        addChild(decl, createVarRef(name, vt, NULL, h->line));
        setRight(decl, typeNode);
        decl->type_def = typeNode;
        setTypeAST(decl, vt);
        addChild(h->decls, decl);
    }
    *at = createVarRef(name, vt, type, h->line);
    (*at)->parent = parent;
    addChild(h->pre, createAssignment(createVarRef(name, vt, type, h->line), value, h->line));
    return true;
}

/* Pointer `name` is only followed, compared and copied in `node`. */
static bool withOnlyReads(AST *node, const char *name) {
    if (!node) return true;
    if (astNoRoomFor(node) || withNameIs(node, name) ||
        node->type == AST_PROCEDURE_DECL || node->type == AST_FUNCTION_DECL) return false;
    bool reads = node->type == AST_DEREFERENCE || node->type == AST_BINARY_OP;
    if (!(reads && withNameIs(node->left, name)) && !withOnlyReads(node->left, name)) return false;
    if (!((reads || node->type == AST_ASSIGN) && withNameIs(node->right, name)) && !withOnlyReads(node->right, name)) return false;
    if (!withOnlyReads(node->extra, name)) return false;
    for (int i = 0; i < node->child_count; i++) {
        if (!withOnlyReads(node->children[i], name)) return false;
    }
    return true;
}

static bool withTakesAddress(AST *node, const char *name) {
    if (!node) return false;
    if (astNoRoomFor(node) || (node->type == AST_ADDR_OF && withNameIs(node->left, name)) ||
        withTakesAddress(node->left, name) || withTakesAddress(node->right, name) || withTakesAddress(node->extra, name)) return true;
    for (int i = 0; i < node->child_count; i++) {
        if (withTakesAddress(node->children[i], name)) return true;
    }
    return false;
}

/* The body can't make `pointer` point elsewhere: a variable of the routine's
 * own, which it only reads, out of reach of any other routine. */
static bool withPointerStays(AST *pointer, const WithHold *h) {
    if (pointer->type != AST_VARIABLE || !pointer->token || !pointer->token->value || typeAsField(pointer)) return false;
    AST *decl = withLookupDecl(pointer), *routine = h->with, *owner = decl;
    while (routine && routine->type != AST_PROCEDURE_DECL && routine->type != AST_FUNCTION_DECL) routine = routine->parent;
    while (owner && owner->type != AST_PROCEDURE_DECL && owner->type != AST_FUNCTION_DECL) owner = owner->parent;
    if (!routine || owner != routine || decl->type != AST_VAR_DECL || decl->by_ref) return false;
    AST *block = routine->type == AST_FUNCTION_DECL ? routine->extra : routine->right;
    AST *decls = getDeclsCompound(block);
    for (int i = 0; decls && i < decls->child_count; i++) {
        AST *d = decls->children[i];
        if (d && (d->type == AST_PROCEDURE_DECL || d->type == AST_FUNCTION_DECL)) return false;
    }
    return withOnlyReads(h->body, pointer->token->value) && !withTakesAddress(block, pointer->token->value) &&
           !withTakesAddress(h->body, pointer->token->value);
}

/* `node` may give a variable another dynamic array, or the one it has another
 * length: it assigns something that is an array or may hold one, or runs a
 * routine of the program or of a unit, which can do either. */
static bool withMayChangeArrays(AST *node) {
    if (!node) return false;
    if (astNoRoomFor(node)) return true;
    const char *name = node->token ? node->token->value : NULL;
    if (node->type == AST_ASSIGN) {
        AST *type = withResolvedType(withTargetDeclaredType(node->left, 0));
        VarType vt = type ? type->var_type : TYPE_UNKNOWN;
        if (vt == TYPE_ARRAY || vt == TYPE_RECORD || vt == TYPE_VOID || vt == TYPE_UNKNOWN) return true;
    } else if (node->type == AST_PROCEDURE_CALL) {
        AST *root = gProgramRoot ? gProgramRoot : gDesugarRoot;
        if (!name || node->left || withLookupDecl(node) || resolveProcedureSymbolInScope(name, node, root)) return true;
        if (!isBuiltin(name) && !pascalIsStringCastName(name) && pascalCastTargetType(name) == TYPE_VOID && !lookupType(name)) return true;
        if (strcasecmp(name, "setlength") == 0) {
            AST *type = node->child_count > 0 ? withResolvedType(withTargetDeclaredType(node->children[0], 0)) : NULL;
            if (!type || !isPascalStringType(type->var_type)) return true;
        }
    } else if (withCallResult(node) || (node->type == AST_ADDR_OF && node->left && node->left->type == AST_VARIABLE &&
                                        node->left->token && !typeAsField(node->left) &&
                                        (!withLookupDecl(node->left) || withLookupDecl(node->left)->type != AST_VAR_DECL))) {
        return true; /* f, r.f; @f, which something else calls */
    }
    if (withMayChangeArrays(node->left) || withMayChangeArrays(node->right) || withMayChangeArrays(node->extra)) return true;
    for (int i = 0; i < node->child_count; i++) {
        if (withMayChangeArrays(node->children[i])) return true;
    }
    return false;
}

/* Holds the address of *at, an element of a dynamic array. SetLength takes an
 * address along; the array it leads into lives on for it, so it is let go
 * after the body. */
static bool withHoldAddress(AST **at, WithHold *h) {
    AST *element = *at, *parent = element->parent;
    AST *base = copyAST(withTargetDeclaredType(element, 0));
    if (!base) return false;
    AST *type = newASTNode(AST_POINTER_TYPE, NULL);
    setTypeAST(type, TYPE_POINTER);
    setRight(type, base);
    AST *address = newASTNode(AST_ADDR_OF, NULL);
    setTypeAST(address, TYPE_POINTER);
    setLeft(address, element);
    AST *held = address;
    bool done = withHold(&held, type, h);
    if (done) {
        AST *target = newASTNode(AST_DEREFERENCE, NULL);
        setLeft(target, held);
        target->parent = parent;
        *at = target;
        addChild(h->post, createAssignment(copyAST(held), createNilLiteral(TYPE_NIL, h->line), h->line));
    } else {
        address->left = NULL;
        element->parent = parent;
        freeAST(address);
    }
    freeAST(type);
    return done;
}

/* A function's own name, which is its result when it is followed or assigned
 * and a call of the function anywhere else. */
static bool withNamesOwnResult(AST *e) {
    if (e->type != AST_VARIABLE || !e->token || !e->token->value || typeAsField(e)) return false;
    for (AST *up = e->parent; up; up = up->parent) {
        if (up->type == AST_FUNCTION_DECL && up->token && up->token->value && withNameIs(e, routineOwnName(up))) {
            AST *decl = withLookupDecl(e);
            return !decl || decl->type == AST_FUNCTION_DECL;
        }
    }
    return false;
}

static void withHoldTarget(AST **at, WithHold *h) {
    AST *e = *at;
    if (!e || astNoRoomFor(e)) return;
    AST *given = withCallResult(e);
    if (given) {
        withHold(at, given, h);
        return;
    }
    if (e->type == AST_FIELD_ACCESS) {
        withHoldTarget(&e->left, h);
        return;
    }
    if (e->type == AST_DEREFERENCE) {
        if (!e->left || withPointerStays(e->left, h)) return;
        AST *type = withTargetDeclaredType(e->left, 0);
        AST *pointer = withResolvedType(type);
        if (withNamesOwnResult(e->left)) return;
        if (pointer && pointer->type == AST_POINTER_TYPE && withHold(&e->left, type, h)) return;
        withHoldTarget(&e->left, h);
        return;
    }
    if (e->type != AST_ARRAY_ACCESS) return;
    AST *array = withResolvedType(withTargetDeclaredType(e->left, 0));
    if (array && array->type == AST_ARRAY_TYPE && array->child_count == 0 && withMayChangeArrays(h->body) &&
        withHoldAddress(at, h)) return;
    withHoldTarget(&e->left, h);
    for (int i = 0; i < e->child_count; i++) {
        AST *idx = e->children[i];
        if (withIndexIsFixed(idx)) continue;
        if (withIndexIsArithmetic(idx) && idx->type != AST_VARIABLE) {
            AST *type = cloneTypeForVar(TYPE_INTEGER, NULL, h->line);
            if (type) withHold(&e->children[i], type, h);
            freeAST(type);
            continue;
        }
        typeAsField(idx);
        AST *type = withTargetDeclaredType(idx, 0);
        AST *resolved = withResolvedType(type);
        VarType vt = resolved ? resolved->var_type : TYPE_UNKNOWN;
        if (isOrdinalType(vt) || vt == TYPE_BOOLEAN) withHold(&e->children[i], type, h);
    }
}

/* Names in *at that the parser took for a procedure's but are a field's. */
static void dropGuesses(AST **at) {
    AST *e = *at;
    if (!e || astNoRoomFor(e)) return;
    if (e->type == AST_ADDR_OF && e->bare_name && e->left) {
        AST *member = memberInScope(e->left);
        if (member && member->type == AST_VAR_DECL) *at = withoutGuess(e);
        return;
    }
    dropGuesses(&e->left);
    dropGuesses(&e->right);
    for (int i = 0; i < e->child_count; i++) dropGuesses(&e->children[i]);
}

/* `with target do body` becomes the body, each field under its full name. */
static AST *rewriteWith(AST *node) {
    dropGuesses(&node->left);
    AST *target = node->left, *body = node->right;
    typeAsField(target);
    AST *recordType = resolveRecordTypeForWithTarget(target);
    if (!recordType || recordType->type != AST_RECORD_TYPE) {
        /* what no declaration tells, the type pass may */
        AST *routine = node->parent, *root = gProgramRoot ? gProgramRoot : gDesugarRoot;
        while (routine && routine->type != AST_PROCEDURE_DECL && routine->type != AST_FUNCTION_DECL) routine = routine->parent;
        annotateTypes(target, routine, root);
        recordType = resolveRecordTypeForWithTarget(target);
    }
    if (!recordType || recordType->type != AST_RECORD_TYPE) {
        fprintf(stderr, "%s: Type error: WITH target must be a record expression.\n", pscalLineName(nodeLine(node)));
        pascal_semantic_error_count++;
        freeAST(node);
        return newASTNode(AST_NOOP, NULL);
    }
    AST *pre = newASTNode(AST_COMPOUND, NULL), *post = newASTNode(AST_COMPOUND, NULL);
    WithHold h = { node, body, forInScopeDecls(node), pre, post, nodeLine(target), 1, 0 };
    for (AST *up = node->parent; up; up = up->parent) h.level += up->type == AST_WITH;
    if (h.decls) withHoldTarget(&node->left, &h);
    target = node->left;
    node->right = NULL;
    body = rewriteWithFieldReferences(body, target, recordType);
    freeAST(node);
    if (pre->child_count == 0) {
        freeAST(pre);
        freeAST(post);
        return body;
    }
    addChild(pre, body);
    if (post->child_count > 0) addChild(pre, post);
    else freeAST(post);
    return pre;
}

/* name(x), where the variable `name` holds a routine but is called like a
 * standard type or a built-in: a call without a name, as Ops[i](x) is, or it
 * would be taken for the cast or the built-in. */
static void callVariable(AST *node) {
    const char *name = node->type == AST_PROCEDURE_CALL && !node->left && !node->bare_name && node->token ? node->token->value : NULL;
    if (!name || (!isBuiltin(name) && !pascalIsStringCastName(name) && pascalCastTargetType(name) == TYPE_VOID)) return;
    AST *decl = withLookupDecl(node);
    AST *type = decl && decl->type == AST_VAR_DECL ? resolveTypeAliasLocal(decl->right) : NULL;
    if (type && type->type == AST_TYPE_DECL && type->left) type = resolveTypeAliasLocal(type->left);
    if (!type || type->type != AST_PROC_PTR_TYPE) return;
    setLeft(node, newASTNode(AST_VARIABLE, node->token));
    freeToken(node->token);
    node->token = NULL;
}

static AST *nameFields(AST *node) {
    if (!node || astNoRoomFor(node) || node->type == AST_TYPE_DECL || node->type == AST_TYPE_REFERENCE) return node;
    AST *part = nameFields(node->left);
    if (part != node->left) setLeft(node, part);
    part = nameFields(node->right);
    if (part != node->right) setRight(node, part);
    part = nameFields(node->extra);
    if (part != node->extra) setExtra(node, part);
    for (int i = 0; i < node->child_count; i++) {
        part = nameFields(node->children[i]);
        if (part == node->children[i]) continue;
        astPutChild(node, i, part);
        part->parent = node;
    }
    if (node->type == AST_FUNCTION_DECL || node->type == AST_PROCEDURE_DECL) {
        pasRewriteMethodBody(node); /* what no with in it has taken */
    }
    callVariable(node);
    return node->type == AST_WITH && node->left && node->right ? rewriteWith(node) : node;
}

/* Puts the full name of each field where a with, the inner ones first, or a
 * method lets the program write the bare one. Until then a name in there may
 * be the field or what has that name outside, so this comes before all else
 * that looks at names. */
void pascalNameFields(AST *root) {
    AST *saved = gDesugarRoot;
    gDesugarRoot = root;
    nameFields(root);
    gDesugarRoot = saved;
}

/* How try and raise are lowered.
 *
 *   try B except H end      pending := false; message := '';
 *                           if __pas_try_enter() then B;
 *                           __pas_try_leave();
 *                           if pending then begin pending := false; H end
 *
 *   raise m                 message := m; [__pas_raise_check(message);]
 *                           pending := true; __pas_raise_unwind()
 *
 * __pas_try_enter records where it was called and answers true.
 * __pas_raise_unwind leaves every routine above the innermost open try and
 * returns from that try's __pas_try_enter again, with false, so the body is
 * skipped and the handler runs: nothing after the raise runs, in any routine
 * on the way. __pas_raise_check ends the program when no try is open; it is
 * called where none of this routine's is, before the flag is set (the flag
 * is the program's, and a try in another thread tests it too).
 *
 * A raise used to set the flag and return. The rest of the calling statement
 * then ran with its stores skipped by the VM, as far as a test of the flag
 * after a statement of a try body; with no try open the program ran on like
 * that to its end.
 *
 * gTryNesting is how many try bodies of the current routine enclose the
 * statement being lowered; an `exit` there leaves them all first. */
static PSCAL_THREAD_LOCAL int gTryNesting = 0;
/* The same count since the innermost loop around the statement: a break or
 * continue leaves that many. */
static PSCAL_THREAD_LOCAL int gTryNestingInLoop = 0;

static AST *createCallStatement(const char *name, AST *arg, int line) {
    Token *tok = newToken(TOKEN_IDENTIFIER, name, line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, tok);
    freeToken(tok);
    if (arg) {
        addChild(call, arg);
    }
    setTypeAST(call, TYPE_VOID);
    return call;
}

/* The try bodies around the statement being lowered, outermost first, and
 * for a try..finally its finally part. */
#define TRY_SCOPE_MAX 64
typedef struct {
    AST *finallyBody;
    ThrowDesugarMode mode;
} TryScope;
static PSCAL_THREAD_LOCAL TryScope gTryScopes[TRY_SCOPE_MAX];

/* An exit, break or continue leaves `count` try bodies, innermost first:
 * each is closed, and a finally part runs on the way out, as it does when
 * the body ends or raises. */
static void appendTryLeaves(AST *leaving, int count, AST *at, VarType currentFunctionType) {
    int line = nodeLine(at);
    int nesting = gTryNesting;
    int inLoop = gTryNestingInLoop;
    for (int k = 0; k < count && k < nesting; k++) {
        int idx = nesting - 1 - k;
        addChild(leaving, createCallStatement("__pas_try_leave", NULL, line));
        if (idx >= TRY_SCOPE_MAX || !gTryScopes[idx].finallyBody) {
            continue;
        }
        AST *copy = copyAST(gTryScopes[idx].finallyBody);
        if (!copy) {
            continue;
        }
        copy->parent = at->parent; /* hidden variables are declared by walking up */
        gTryNesting = idx;
        gTryNestingInLoop = (inLoop > k + 1) ? inLoop - (k + 1) : 0;
        copy = desugarNode(copy, currentFunctionType, gTryScopes[idx].mode);
        gTryNesting = nesting;
        gTryNestingInLoop = inLoop;
        addChild(leaving, copy);
    }
}

static AST *createRaiseCheck(int line) {
    return createCallStatement("__pas_raise_check",
                               createVarRef("__pas_exc_message", TYPE_STRING, NULL, line), line);
}

static AST *forInScopeDecls(AST *node);
static bool forInDeclareHidden(AST *decls, const char *name, VarType type, AST *declared, int line);
static AST *pasCallParams(AST *call);
static PSCAL_THREAD_LOCAL int gFinallyCounter = 0;

static AST *desugarTryNode(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode) {
    AST *tryBlock = node->left;
    AST *hiddenDecls = forInScopeDecls(node);
    AST *handlerNode = node->right;
    AST *handlerBody = NULL;
    AST *handlerVar = NULL;
    int labelLine = 0;
    bool isFinally = false;
    /* The handlers of an except part, in order (the parser chains them). */
    enum { CATCH_CLAUSE_MAX = 32 };
    struct { char *typeName; AST *var; AST *body; bool isElse; } clauses[CATCH_CLAUSE_MAX];
    int clauseCount = 0;

    node->left = NULL;
    node->right = NULL;

    if (handlerNode && handlerNode->type == AST_FINALLY) {
        isFinally = true;
        handlerVar = handlerNode->left;
        handlerNode->left = NULL;
        handlerBody = handlerNode->right;
        handlerNode->right = NULL;
        /* Hidden variables are declared by walking up from a nested statement. */
        if (handlerBody) handlerBody->parent = node;
        freeAST(handlerNode);
    } else {
        while (handlerNode) {
            AST *next = handlerNode->extra;
            handlerNode->extra = NULL;
            if (clauseCount < CATCH_CLAUSE_MAX) {
                clauses[clauseCount].typeName =
                    (handlerNode->token && handlerNode->token->value) ? strdup(handlerNode->token->value) : NULL;
                clauses[clauseCount].var = handlerNode->left;
                clauses[clauseCount].body = handlerNode->right;
                clauses[clauseCount].isElse = handlerNode->i_val == 1;
                handlerNode->left = NULL;
                handlerNode->right = NULL;
                if (clauses[clauseCount].body) clauses[clauseCount].body->parent = node;
                clauseCount++;
            } else {
                fprintf(stderr, "%s: Too many handlers in one except part.\n", pscalLineName(nodeLine(handlerNode)));
                pascal_semantic_error_count++;
            }
            freeAST(handlerNode);
            handlerNode = next;
        }
    }

    ThrowDesugarMode handlerThrowMode =
        (throwMode == THROW_MODE_RETURN) ? THROW_MODE_RETURN : THROW_MODE_PROPAGATE_PENDING;

    if (tryBlock) {
        labelLine = nodeLine(tryBlock);
        if (gTryNesting < TRY_SCOPE_MAX) {
            /* Still as written: an exit, break or continue in the body
             * lowers its own copy (appendTryLeaves). */
            gTryScopes[gTryNesting].finallyBody = isFinally ? handlerBody : NULL;
            gTryScopes[gTryNesting].mode = handlerThrowMode;
        }
        gTryNesting++;
        gTryNestingInLoop++;
        tryBlock = desugarNode(tryBlock, currentFunctionType, THROW_MODE_TRY_BREAK);
        gTryNestingInLoop--;
        gTryNesting--;
    }

    if (handlerBody) {
        handlerBody = desugarNode(handlerBody, currentFunctionType, handlerThrowMode);
    }
    if (handlerVar) {
        freeAST(handlerVar);
    }
    /* Each except part keeps its own copy of the exception: a try inside a
     * handler sets the program's message and class, and the handler's E and
     * a bare `raise;` after it are still the outer exception. */
    char snapMessage[48], snapClass[48];
    bool snapped = false;
    const char *savedHandlerMessage = gHandlerMessageVar;
    const char *savedHandlerClass = gHandlerClassVar;
    if (!isFinally && clauseCount > 0) {
        int id = ++gFinallyCounter;
        snprintf(snapMessage, sizeof(snapMessage), "__handler_message_%d", id);
        snprintf(snapClass, sizeof(snapClass), "__handler_class_%d", id);
        snapped = forInDeclareHidden(hiddenDecls, snapMessage, TYPE_STRING, NULL, labelLine) &&
                  forInDeclareHidden(hiddenDecls, snapClass, TYPE_STRING, NULL, labelLine);
    }
    for (int c = 0; c < clauseCount; c++) {
        if (snapped) {
            gHandlerMessageVar = snapMessage;
            gHandlerClassVar = snapClass;
        }
        if (clauses[c].body) {
            clauses[c].body = desugarNode(clauses[c].body, currentFunctionType, handlerThrowMode);
        }
        if (clauses[c].var && clauses[c].var->token && clauses[c].var->token->value && clauses[c].body) {
            clauses[c].body = rewriteExceptionMessageReferences(clauses[c].body, clauses[c].var->token->value);
        }
        gHandlerMessageVar = savedHandlerMessage;
        gHandlerClassVar = savedHandlerClass;
        if (clauses[c].var) {
            freeAST(clauses[c].var);
            clauses[c].var = NULL;
        }
    }

    AST *result = newASTNode(AST_COMPOUND, NULL);
    addChild(result, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine),
                                      createBooleanLiteral(false, labelLine),
                                      labelLine));
    addChild(result, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, labelLine),
                                      createStringLiteral("", TYPE_STRING, labelLine),
                                      labelLine));

    AST *guarded = newASTNode(AST_COMPOUND, NULL);
    appendStatementsFromBlock(guarded, tryBlock);
    /* True on entry; false when a raise in the body, or in anything it
     * calls, comes back here (see createUnwindCall). */
    AST *enter = createCallStatement("__pas_try_enter", NULL, labelLine);
    setTypeAST(enter, TYPE_BOOLEAN);
    AST *enterIf = newASTNode(AST_IF, NULL);
    setLeft(enterIf, enter);
    setRight(enterIf, guarded);
    /* The body used to sit in a `repeat ... until true` with a test of the
     * pending flag after each statement and a break at each raise. A break
     * or continue the program wrote in a try body then left only that
     * wrapper, not the loop the try was in. */
    addChild(result, enterIf);
    addChild(result, createCallStatement("__pas_try_leave", NULL, labelLine));

    if (isFinally) {
        /* The finally part runs with no exception pending, so its own
         * statements, and a try inside it, work as anywhere else (the VM
         * skips every store while the flag is set); the exception is put
         * back afterwards unless the finally part raised one of its own. */
        char heldName[48], heldMessage[48], heldClass[48];
        int id = ++gFinallyCounter;
        snprintf(heldName, sizeof(heldName), "__finally_pending_%d", id);
        snprintf(heldMessage, sizeof(heldMessage), "__finally_message_%d", id);
        snprintf(heldClass, sizeof(heldClass), "__finally_class_%d", id);
        bool held = forInDeclareHidden(hiddenDecls, heldName, TYPE_BOOLEAN, NULL, labelLine) &&
                    forInDeclareHidden(hiddenDecls, heldMessage, TYPE_STRING, NULL, labelLine) &&
                    forInDeclareHidden(hiddenDecls, heldClass, TYPE_STRING, NULL, labelLine);
        if (held) {
            AST *wasPending = newASTNode(AST_COMPOUND, NULL);
            addChild(wasPending, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine),
                                                  createBooleanLiteral(false, labelLine), labelLine));
            addChild(wasPending, createAssignment(createVarRef(heldName, TYPE_BOOLEAN, NULL, labelLine),
                                                  createBooleanLiteral(true, labelLine), labelLine));
            addChild(wasPending, createAssignment(createVarRef(heldMessage, TYPE_STRING, NULL, labelLine),
                                                  createVarRef("__pas_exc_message", TYPE_STRING, NULL, labelLine),
                                                  labelLine));
            addChild(wasPending, createAssignment(createVarRef(heldClass, TYPE_STRING, NULL, labelLine),
                                                  createVarRef("__pas_exc_class", TYPE_STRING, NULL, labelLine),
                                                  labelLine));
            AST *holdIf = newASTNode(AST_IF, NULL);
            setLeft(holdIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
            setRight(holdIf, wasPending);
            setExtra(holdIf, createAssignment(createVarRef(heldName, TYPE_BOOLEAN, NULL, labelLine),
                                              createBooleanLiteral(false, labelLine), labelLine));
            addChild(result, holdIf);
        }
        appendStatementsFromBlock(result, handlerBody);
        if (held) {
            AST *putBack = newASTNode(AST_COMPOUND, NULL);
            addChild(putBack, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, labelLine),
                                               createVarRef(heldMessage, TYPE_STRING, NULL, labelLine),
                                               labelLine));
            addChild(putBack, createAssignment(createVarRef("__pas_exc_class", TYPE_STRING, NULL, labelLine),
                                               createVarRef(heldClass, TYPE_STRING, NULL, labelLine),
                                               labelLine));
            addChild(putBack, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine),
                                               createBooleanLiteral(true, labelLine), labelLine));
            AST *putBackIf = newASTNode(AST_IF, NULL);
            setLeft(putBackIf, createVarRef(heldName, TYPE_BOOLEAN, NULL, labelLine));
            setRight(putBackIf, putBack);
            addChild(result, putBackIf);
        }

        /* The finally part has run; an exception still pending goes on to
         * the next try out, and ends the program if there is none. */
        AST *onward = newASTNode(AST_COMPOUND, NULL);
        addChild(onward, createRaiseCheck(labelLine));
        addChild(onward, createUnwindCall(labelLine));
        AST *uncaughtIf = newASTNode(AST_IF, NULL);
        setLeft(uncaughtIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
        setRight(uncaughtIf, onward);
        addChild(result, uncaughtIf);

        if (throwMode == THROW_MODE_RETURN) {
            AST *propagateIfBody = newASTNode(AST_COMPOUND, NULL);
            Token *retTok = newToken(TOKEN_RETURN, "return", labelLine, 0);
            AST *ret = newASTNode(AST_RETURN, retTok);
            AST *retValue = createDefaultReturnValue(currentFunctionType, NULL, labelLine);
            setLeft(ret, retValue);
            setTypeAST(ret, currentFunctionType);
            addChild(propagateIfBody, ret);

            AST *propagateIf = newASTNode(AST_IF, NULL);
            setLeft(propagateIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
            setRight(propagateIf, propagateIfBody);
            addChild(result, propagateIf);
        }
    } else {
        /* if pending then
         *   if <name is T1's> then begin pending := false; H1 end
         *   else if <name is T2's> then ...
         *   else <the else part, or on to the next try out>
         * A handler for Exception, a bare except part and an else part take
         * whatever reaches them; handlers after one can never run. */
        AST *ifBody = newASTNode(AST_COMPOUND, NULL);
        AST *lastIf = NULL;
        bool caughtAll = false;
        for (int c = 0; c < clauseCount; c++) {
            AST *body = newASTNode(AST_COMPOUND, NULL);
            addChild(body, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine),
                                            createBooleanLiteral(false, labelLine),
                                            labelLine));
            if (snapped) {
                /* After the flag is cleared: the VM skips stores while it is set. */
                addChild(body, createAssignment(createVarRef(snapMessage, TYPE_STRING, NULL, labelLine),
                                                createVarRef("__pas_exc_message", TYPE_STRING, NULL, labelLine),
                                                labelLine));
                addChild(body, createAssignment(createVarRef(snapClass, TYPE_STRING, NULL, labelLine),
                                                createVarRef("__pas_exc_class", TYPE_STRING, NULL, labelLine),
                                                labelLine));
            }
            appendStatementsFromBlock(body, clauses[c].body);
            AST *test = NULL;
            if (!caughtAll && clauses[c].typeName && !clauses[c].isElse) {
                test = createExceptionMatch(clauses[c].typeName, labelLine);
            }
            free(clauses[c].typeName);
            if (caughtAll) {
                freeAST(body);
                continue;
            }
            AST *piece = body;
            if (test) {
                piece = newASTNode(AST_IF, NULL);
                setLeft(piece, test);
                setRight(piece, body);
            } else {
                caughtAll = true;
            }
            if (lastIf) setExtra(lastIf, piece); else addChild(ifBody, piece);
            lastIf = test ? piece : lastIf;
        }
        if (!caughtAll) {
            /* None of the handlers is for this exception: it goes on. */
            AST *onward = newASTNode(AST_COMPOUND, NULL);
            addChild(onward, createRaiseCheck(labelLine));
            addChild(onward, createUnwindCall(labelLine));
            if (lastIf) setExtra(lastIf, onward); else addChild(ifBody, onward);
        }

        AST *catchIf = newASTNode(AST_IF, NULL);
        setLeft(catchIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
        setRight(catchIf, ifBody);
        addChild(result, catchIf);

        if (!caughtAll && throwMode == THROW_MODE_RETURN) {
            Token *retTok = newToken(TOKEN_RETURN, "return", labelLine, 0);
            AST *ret = newASTNode(AST_RETURN, retTok);
            setLeft(ret, createDefaultReturnValue(currentFunctionType, NULL, labelLine));
            setTypeAST(ret, currentFunctionType);
            AST *propagateIf = newASTNode(AST_IF, NULL);
            setLeft(propagateIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
            setRight(propagateIf, ret);
            addChild(result, propagateIf);
        }
    }

    free(node);
    return result;
}

static AST *desugarThrowNode(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode) {
    if (!node) {
        return NULL;
    }

    int line = node->i_val;
    AST *expr = node->left;
    AST *messageExpr = NULL;
    node->left = NULL;
    /* The name the exception goes by: the one written (the parser checked
     * it), Exception for a plain message, and unchanged for a bare raise. */
    const char *className = "Exception";
    /* EName.Create(msg): the message was built by the parser (a Format call
     * for CreateFmt) and has no type yet. */
    bool namedClass = node->right != NULL;
    if (node->right) {
        const char *written = (node->right->token) ? node->right->token->value : NULL;
        const char *canonical = pascalExceptionCanonicalName(written);
        if (canonical) className = canonical;
        freeAST(node->right);
        node->right = NULL;
    }
    AST *restoreClass = NULL;
    if (!expr) {
        className = NULL;
        /* A bare `raise;` re-raises the exception its handler is for (a try
         * inside the handler may have set the program's to another). */
        messageExpr = createVarRef(gHandlerMessageVar ? gHandlerMessageVar : "__pas_exc_message",
                                   TYPE_STRING, NULL, line);
        if (gHandlerClassVar) {
            restoreClass = createAssignment(createVarRef("__pas_exc_class", TYPE_STRING, NULL, line),
                                            createVarRef(gHandlerClassVar, TYPE_STRING, NULL, line), line);
        }
    } else if (namedClass || expr->type == AST_STRING || expr->var_type == TYPE_STRING ||
               expr->var_type == TYPE_CHAR) {
        /* Any string or char expression is the message. Only a literal used
         * to be kept: `raise s`, `raise 'a' + s` or a function's result was
         * freed unevaluated, so E.Message was empty and a mistake in it was
         * never reported. */
        messageExpr = expr;
        expr = NULL;
        /* The message is lowered like any expression (L.Count in
         * raise E.Create(Format('%d', [L.Count]))). */
        messageExpr = desugarNode(messageExpr, currentFunctionType, throwMode);
    } else {
        if (expr->var_type == TYPE_UNKNOWN || expr->var_type == TYPE_VOID) {
            /* No type: an undeclared name (`raise nosuch`, `raise foo.bar('x')`,
             * `raise Exception.Create('x')`; PSCAL has no classes) or a
             * procedure. Name the leftmost identifier. */
            AST *head = expr;
            while (head->left) head = head->left;
            const char *name = (head->token && head->token->value) ? head->token->value : "?";
            if (name[0] == 'e' || name[0] == 'E') {
                fprintf(stderr, "%s: raise needs a string message or a standard exception name; '%s' is neither (PSCAL has no classes: write raise Exception.Create('...') or raise '...').\n",
                        pscalLineName(line), pscalPlainName(name));
            } else {
                fprintf(stderr, "%s: raise needs a string message; '%s' is undeclared or has no value.\n",
                        pscalLineName(line), pscalPlainName(name));
            }
        } else {
            fprintf(stderr, "%s: raise needs a string message, not %s.\n", pscalLineName(line),
                    varTypeToString(expr->var_type));
        }
        pascal_semantic_error_count++;
        freeAST(expr);
        messageExpr = createStringLiteral("", TYPE_STRING, line);
    }

    /* Inside a try body of this routine, or in a handler that is itself
     * inside one: a try is open, so there is nothing to ask. */
    if (throwMode == THROW_MODE_TRY_BREAK || throwMode == THROW_MODE_PROPAGATE_PENDING) {
        AST *result = createThrowPendingBlock(messageExpr, className, line);
        if (restoreClass) {
            AST *wrap = newASTNode(AST_COMPOUND, NULL);
            addChild(wrap, restoreClass);
            addChild(wrap, result);
            result = wrap;
        }
        free(node);
        return result;
    }

    AST *result = newASTNode(AST_COMPOUND, NULL);
    if (restoreClass) addChild(result, restoreClass);
    if (className) {
        addChild(result, createAssignment(createVarRef("__pas_exc_class", TYPE_STRING, NULL, line),
                                          createStringLiteral(className, TYPE_STRING, line), line));
    }
    addChild(result, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, line),
                                      messageExpr,
                                      line));
    /* No try of this routine is around the raise; one of a caller's may be.
     * Asked before the flag is set: the flag is the program's, and a try
     * open in another thread would take an exception that is not its own. */
    addChild(result, createRaiseCheck(line));
    addChild(result, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, line),
                                      createBooleanLiteral(true, line),
                                      line));
    addChild(result, createUnwindCall(line));

    Token *retTok = newToken(TOKEN_RETURN, "return", line, 0);
    AST *ret = newASTNode(AST_RETURN, retTok);
    AST *retValue = createDefaultReturnValue(currentFunctionType, NULL, line);
    setLeft(ret, retValue);
    setTypeAST(ret, currentFunctionType);
    addChild(result, ret);

    free(node);
    return result;
}

static AST *desugarForInNode(AST *node);

/* The program names ExitCode without declaring it: it is declared for it,
 * and is the program's status when the main block ends or Halt is called
 * with no status. */
static PSCAL_THREAD_LOCAL bool gExitCodeDeclared = false;

/* RandSeed: a program that names it (and declares no RandSeed of its own) gets
 * Free Pascal's random numbers. Its reads and stores of RandSeed, and its
 * Random and Randomize, become the __pas_randseed / __pas_mt_random builtins,
 * which run fpc 3.2.2's Mersenne Twister. Other programs keep PSCAL's
 * generator (owner's choice, 2026-12-14). */
static bool declsDeclare(AST *decls, const char *name) {
    for (int i = 0; decls && i < decls->child_count; i++) {
        AST *child = decls->children[i];
        if (!child) continue;
        if (child->token && child->token->value && strcasecmp(child->token->value, name) == 0) return true;
        if (child->type == AST_VAR_DECL) {
            for (int j = 0; j < child->child_count; j++) {
                AST *v = child->children[j];
                if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return true;
            }
        }
    }
    return false;
}

static bool nodeIsName(AST *n, const char *name) {
    return n && n->token && n->token->value && strcasecmp(n->token->value, name) == 0;
}

static void randRetarget(AST *n, const char *name) {
    int line = n->token ? n->token->line : 0;
    Token *t = newToken(TOKEN_IDENTIFIER, name, line, 0);
    if (n->token) freeToken(n->token);
    n->token = t;
    n->type = AST_PROCEDURE_CALL;
}

static AST *randSeedRead(int line) {
    Token *t = newToken(TOKEN_IDENTIFIER, "__pas_randseed", line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, t);
    freeToken(t);
    addChild(call, createNumberLiteral(0, TYPE_INTEGER, line));
    addChild(call, createNumberLiteral(0, TYPE_INTEGER, line));
    setTypeAST(call, TYPE_UINT32);
    return call;
}

static void rewriteRandSeedUses(AST *n, bool ownRandom) {
    if (!n || astNoRoomFor(n)) return;
    int line = n->token ? n->token->line : 0;
    if (n->type == AST_ASSIGN && n->left && n->left->type == AST_VARIABLE && nodeIsName(n->left, "randseed")) {
        AST *rhs = n->right;
        n->right = NULL;
        freeAST(n->left);
        n->left = NULL;
        randRetarget(n, "__pas_randseed");
        addChild(n, createNumberLiteral(1, TYPE_INTEGER, line));
        addChild(n, rhs);
        setTypeAST(n, TYPE_VOID);
        rewriteRandSeedUses(rhs, ownRandom);
        return;
    }
    if (n->type == AST_PROCEDURE_CALL && !n->left && (nodeIsName(n, "inc") || nodeIsName(n, "dec")) &&
        n->child_count >= 1 && n->children[0] && n->children[0]->type == AST_VARIABLE &&
        nodeIsName(n->children[0], "randseed")) {
        bool inc = nodeIsName(n, "inc");
        AST *step = (n->child_count >= 2) ? n->children[1] : createNumberLiteral(1, TYPE_INTEGER, line);
        if (n->child_count >= 2) { n->children[1] = NULL; }
        freeAST(n->children[0]);
        n->children[0] = NULL;
        n->child_count = 0;
        rewriteRandSeedUses(step, ownRandom);
        AST *sum = createBinary(inc ? TOKEN_PLUS : TOKEN_MINUS, inc ? "+" : "-", randSeedRead(line), step, line);
        randRetarget(n, "__pas_randseed");
        addChild(n, createNumberLiteral(1, TYPE_INTEGER, line));
        addChild(n, sum);
        setTypeAST(n, TYPE_VOID);
        return;
    }
    if (n->type == AST_VARIABLE && nodeIsName(n, "randseed")) {
        randRetarget(n, "__pas_randseed");
        addChild(n, createNumberLiteral(0, TYPE_INTEGER, line));
        addChild(n, createNumberLiteral(0, TYPE_INTEGER, line));
        setTypeAST(n, TYPE_UINT32);
        return;
    }
    if (!ownRandom && !n->left && (n->type == AST_PROCEDURE_CALL || n->type == AST_VARIABLE)) {
        if (nodeIsName(n, "random") && n->child_count == 0) {
            randRetarget(n, "__pas_mt_random_real");
            setTypeAST(n, TYPE_REAL);
            return;
        }
        if (nodeIsName(n, "random") && n->type == AST_PROCEDURE_CALL && n->child_count == 1) {
            rewriteRandSeedUses(n->children[0], ownRandom);
            randRetarget(n, "__pas_mt_random");
            setTypeAST(n, TYPE_INT64);
            return;
        }
        if (nodeIsName(n, "randomize") && n->child_count == 0) {
            randRetarget(n, "__pas_randseed");
            addChild(n, createNumberLiteral(2, TYPE_INTEGER, line));
            addChild(n, createNumberLiteral(0, TYPE_INTEGER, line));
            setTypeAST(n, TYPE_VOID);
            return;
        }
    }
    rewriteRandSeedUses(n->left, ownRandom);
    rewriteRandSeedUses(n->right, ownRandom);
    rewriteRandSeedUses(n->extra, ownRandom);
    for (int i = 0; i < n->child_count; i++) rewriteRandSeedUses(n->children[i], ownRandom);
}

static bool astNamesVariable(AST *node, const char *name) {
    if (!node || astNoRoomFor(node)) return false;
    if (node->type == AST_VARIABLE && node->token && node->token->value &&
        strcasecmp(node->token->value, name) == 0) {
        return true;
    }
    if (astNamesVariable(node->left, name) || astNamesVariable(node->right, name) ||
        astNamesVariable(node->extra, name)) {
        return true;
    }
    for (int i = 0; i < node->child_count; i++) {
        if (astNamesVariable(node->children[i], name)) return true;
    }
    return false;
}


/* ---- TStringList ----
 *
 * The Classes unit (lib/pascal/classes.pl) defines TStringList as a pointer
 * to the record TPscalStringListData, whose methods do the work. A Free
 * Pascal program uses it with class syntax; here that becomes calls:
 *   TStringList.Create           PscalStringListCreate
 *   L.Free / FreeAndNil(L)       PscalStringListFree(L) (then L := nil)
 *   L[i], L.Strings[i]           L.PscGet(i), and L.PscPut(i, v) when written
 *   L.Text, L.Count ...          L.PscGetText, L.PscSetText(v) ...
 *   L.Names[i], L.Values[n] ...  L.PscGetName(i), L.PscSetValue(n, v) ...
 *   for S in L do                a loop over L.PscGet(i) while i < Count
 * A list is recognised by its type: a pointer to TPscalStringListData. */
typedef struct {
    const char *name;
    const char *getter;
    const char *setter;
    VarType type;
    bool indexed;
} PasStringListProperty;

static const PasStringListProperty kPasStringListProps[] = {
    { "Count", "PscGetCount", NULL, TYPE_INTEGER, false },
    { "Capacity", "PscGetCapacity", "PscSetCapacity", TYPE_INTEGER, false },
    { "Text", "PscGetText", "PscSetText", TYPE_STRING, false },
    { "CommaText", "PscGetCommaText", "PscSetCommaText", TYPE_STRING, false },
    { "DelimitedText", "PscGetDelimitedText", "PscSetDelimitedText", TYPE_STRING, false },
    { "Delimiter", "PscGetDelimiter", "PscSetDelimiter", TYPE_CHAR, false },
    { "QuoteChar", "PscGetQuoteChar", "PscSetQuoteChar", TYPE_CHAR, false },
    { "StrictDelimiter", "PscGetStrictDelimiter", "PscSetStrictDelimiter", TYPE_BOOLEAN, false },
    { "NameValueSeparator", "PscGetNameValueSeparator", "PscSetNameValueSeparator", TYPE_CHAR, false },
    { "Sorted", "PscGetSorted", "PscSetSorted", TYPE_BOOLEAN, false },
    { "Duplicates", "PscGetDuplicates", "PscSetDuplicates", TYPE_ENUM, false },
    { "CaseSensitive", "PscGetCaseSensitive", "PscSetCaseSensitive", TYPE_BOOLEAN, false },
    { "Strings", "PscGet", "PscPut", TYPE_STRING, true },
    { "Names", "PscGetName", NULL, TYPE_STRING, true },
    { "Values", "PscGetValue", "PscSetValue", TYPE_STRING, true },
    { "ValueFromIndex", "PscGetValueFromIndex", "PscSetValueFromIndex", TYPE_STRING, true },
};

static const PasStringListProperty *pasStringListProperty(const char *name) {
    if (!name) return NULL;
    for (size_t i = 0; i < sizeof(kPasStringListProps) / sizeof(kPasStringListProps[0]); i++) {
        if (strcasecmp(kPasStringListProps[i].name, name) == 0) return &kPasStringListProps[i];
    }
    return NULL;
}

static bool pasTypeIsStringList(AST *t) {
    for (int guard = 0; t && guard < 32; guard++) {
        if ((t->type == AST_TYPE_REFERENCE || t->type == AST_VARIABLE) && t->token && t->token->value) {
            AST *resolved = lookupType(t->token->value);
            if (!resolved || resolved == t) return false;
            t = resolved;
            continue;
        }
        if (t->type == AST_TYPE_DECL) {
            t = t->left;
            continue;
        }
        if (t->type == AST_POINTER_TYPE) {
            AST *base = t->right;
            return base && base->token && base->token->value &&
                   strcasecmp(base->token->value, "TPscalStringListData") == 0;
        }
        return false;
    }
    return false;
}

static bool pasExprIsStringList(AST *e) {
    if (!e || e->var_type != TYPE_POINTER) return false;
    return pasTypeIsStringList(e->type_def);
}

/* `TStringList` (or `TStrings`) written where a value is: the type itself. */
static bool pasNamesStringListType(AST *e) {
    if (!e || e->type != AST_VARIABLE || !e->token || !e->token->value || e->left || e->child_count) {
        return false;
    }
    AST *t = lookupType(e->token->value);
    return t && pasTypeIsStringList(t);
}

static AST *pasStringListCall(AST *receiver, const char *method, VarType type, int line) {
    Token *tok = newToken(TOKEN_IDENTIFIER, method, line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, tok);
    freeToken(tok);
    setLeft(call, receiver);
    setTypeAST(call, type);
    if (type == TYPE_ENUM) {
        call->type_def = lookupType("tduplicates");
    }
    return call;
}

static AST *pasStringListError(AST *node, const char *fmt, const char *name) {
    fprintf(stderr, "%s: Type error: ", pscalLineName(nodeLine(node)));
    fprintf(stderr, fmt, name ? name : "");
    fprintf(stderr, "\n");
    pascal_semantic_error_count++;
    freeAST(node);
    return newASTNode(AST_NOOP, NULL);
}

/* Takes the child out of its parent's slot so the parent can be freed. */
static AST *pasDetach(AST **slot) {
    AST *child = *slot;
    *slot = NULL;
    if (child) child->parent = NULL;
    return child;
}

static AST *pasDetachChild(AST *parent, int i) {
    AST *child = parent->children[i];
    parent->children[i] = NULL;
    if (child) child->parent = NULL;
    return child;
}


/* PWord(p), PUInt64(@s[i]) ...: Free Pascal's predefined typed pointers used
 * as casts (the program did not declare the name). The pointer reads and
 * writes that type over the bytes it points at (__pas_view_pointer). */
static AST *pasRewritePredefinedPointerCast(AST *node) {
    static const struct { const char *name; VarType type; } kCasts[] = {
        {"pboolean", TYPE_BOOLEAN}, {"pbyte", TYPE_BYTE},       {"pshortint", TYPE_INT8},
        {"psmallint", TYPE_INT16},  {"pword", TYPE_WORD},       {"pinteger", TYPE_INT32},
        {"plongint", TYPE_INT32},   {"plongword", TYPE_UINT32}, {"pcardinal", TYPE_UINT32},
        {"pdword", TYPE_UINT32},    {"pint64", TYPE_INT64},     {"pqword", TYPE_UINT64},
        {"puint64", TYPE_UINT64},   {"psingle", TYPE_FLOAT},    {"pdouble", TYPE_DOUBLE},
        {"preal", TYPE_DOUBLE},     {"pnativeint", TYPE_INT64}, {"pnativeuint", TYPE_UINT64},
        {"pptrint", TYPE_INT64},    {"pptruint", TYPE_UINT64},  {"psizeint", TYPE_INT64},
        {"psizeuint", TYPE_UINT64}, {"pint8", TYPE_INT8},       {"puint8", TYPE_UINT8},
        {"pint16", TYPE_INT16},     {"puint16", TYPE_UINT16},   {"pint32", TYPE_INT32},
        {"puint32", TYPE_UINT32},
    };
    if (node->type != AST_PROCEDURE_CALL || node->left || node->child_count != 1 || !node->token ||
        !node->token->value || !node->children[0]) {
        return node;
    }
    const char *name = node->token->value;
    if (name[0] != 'p' && name[0] != 'P') return node;
    for (size_t i = 0; i < sizeof(kCasts) / sizeof(kCasts[0]); i++) {
        if (strcasecmp(name, kCasts[i].name) != 0) continue;
        if (lookupType(name) || lookupProcedure(name)) return node;
        VarType at = node->children[0]->var_type;
        if (at != TYPE_POINTER && at != TYPE_NIL) return node;
        free(node->token->value);
        node->token->value = strdup("__pas_view_pointer");
        node->token->length = strlen(node->token->value);
        addChild(node, createNumberLiteral((long long)kCasts[i].type, TYPE_INTEGER, nodeLine(node)));
        setTypeAST(node, TYPE_POINTER);
        return node;
    }
    return node;
}

/* Returns the rewritten node, or node itself when it is not list syntax. */
static AST *pasRewriteStringList(AST *node) {
    int line = nodeLine(node);
    /* L[i] := v, L.Strings[i] := v, L.Values[n] := v, L.Text := v ... */
    if (node->type == AST_ASSIGN && node->left && node->right) {
        AST *lhs = node->left;
        if (lhs->type == AST_ARRAY_ACCESS && lhs->child_count == 1) {
            const PasStringListProperty *prop = NULL;
            AST **recvSlot = NULL;
            if (pasExprIsStringList(lhs->left)) {
                prop = pasStringListProperty("strings");
                recvSlot = &lhs->left;
            } else if (lhs->left && lhs->left->type == AST_FIELD_ACCESS && lhs->left->token &&
                       pasExprIsStringList(lhs->left->left)) {
                prop = pasStringListProperty(lhs->left->token->value);
                if (!prop || !prop->indexed) {
                    return node;
                }
                recvSlot = &lhs->left->left;
            }
            if (prop) {
                if (!prop->setter) {
                    return pasStringListError(node, "TStringList's %s cannot be assigned to.", prop->name);
                }
                AST *call = pasStringListCall(pasDetach(recvSlot), prop->setter, TYPE_VOID, line);
                addChild(call, pasDetachChild(lhs, 0));
                addChild(call, pasDetach(&node->right));
                freeAST(node);
                return call;
            }
        }
        if (lhs->type == AST_FIELD_ACCESS && lhs->token && pasExprIsStringList(lhs->left)) {
            const PasStringListProperty *prop = pasStringListProperty(lhs->token->value);
            if (prop && !prop->indexed) {
                if (!prop->setter) {
                    return pasStringListError(node, "TStringList's %s cannot be assigned to.", prop->name);
                }
                AST *call = pasStringListCall(pasDetach(&lhs->left), prop->setter, TYPE_VOID, line);
                addChild(call, pasDetach(&node->right));
                freeAST(node);
                return call;
            }
        }
        return node;
    }
    /* L[i], L.Strings[i], L.Names[i], L.Values[n] ... read */
    if (node->type == AST_ARRAY_ACCESS && node->child_count == 1) {
        if (pasExprIsStringList(node->left)) {
            AST *call = pasStringListCall(pasDetach(&node->left), "PscGet", TYPE_STRING, line);
            addChild(call, pasDetachChild(node, 0));
            freeAST(node);
            return call;
        }
        if (node->left && node->left->type == AST_FIELD_ACCESS && node->left->token &&
            pasExprIsStringList(node->left->left)) {
            const PasStringListProperty *prop = pasStringListProperty(node->left->token->value);
            if (prop && prop->indexed) {
                AST *call = pasStringListCall(pasDetach(&node->left->left), prop->getter, prop->type, line);
                addChild(call, pasDetachChild(node, 0));
                freeAST(node);
                return call;
            }
        }
        return node;
    }
    /* L.Count, L.Text ... read; TStringList.Create */
    if (node->type == AST_FIELD_ACCESS && node->token && node->token->value) {
        if (strcasecmp(node->token->value, "create") == 0 && pasNamesStringListType(node->left)) {
            AST *call = newASTNode(AST_PROCEDURE_CALL, NULL);
            Token *tok = newToken(TOKEN_IDENTIFIER, "PscalStringListCreate", line, 0);
            call->token = tok;
            setTypeAST(call, TYPE_POINTER);
            call->type_def = lookupType("tstringlist");
            freeAST(node);
            return call;
        }
        if (pasExprIsStringList(node->left)) {
            const PasStringListProperty *prop = pasStringListProperty(node->token->value);
            if (prop && !prop->indexed) {
                AST *call = pasStringListCall(pasDetach(&node->left), prop->getter, prop->type, line);
                freeAST(node);
                return call;
            }
            if (prop && prop->indexed) {
                return pasStringListError(node, "TStringList's %s needs an index.", prop->name);
            }
            AST *data = lookupType("TPscalStringListData");
            if (strcasecmp(node->token->value, "free") != 0 &&
                !findRecordMethod(data, node->token->value) && !findRecordFieldDecl(data, node->token->value)) {
                return pasStringListError(node, "TStringList has no '%s' in PSCAL Pascal (no objects, owned objects or custom sorts).",
                                          node->token->value);
            }
        }
    }
    if (node->type == AST_PROCEDURE_CALL && node->token && node->token->value) {
        const char *name = node->token->value;
        /* TStringList.Create() */
        if (strcasecmp(name, "create") == 0 && node->child_count == 0 && pasNamesStringListType(node->left)) {
            freeAST(pasDetach(&node->left));
            free(node->token->value);
            node->token->value = strdup("PscalStringListCreate");
            node->token->length = strlen(node->token->value);
            setTypeAST(node, TYPE_POINTER);
            node->type_def = lookupType("tstringlist");
            return node;
        }
        /* L.Free */
        if (strcasecmp(name, "free") == 0 && node->child_count == 0 && pasExprIsStringList(node->left)) {
            AST *call = createCallStatement("PscalStringListFree", pasDetach(&node->left), line);
            freeAST(node);
            return call;
        }
        /* FreeAndNil(L) */
        if (strcasecmp(name, "freeandnil") == 0 && !node->left && node->child_count == 1 &&
            pasExprIsStringList(node->children[0]) && !lookupProcedure("freeandnil")) {
            AST *target = pasDetachChild(node, 0);
            AST *both = newASTNode(AST_COMPOUND, NULL);
            addChild(both, createCallStatement("PscalStringListFree", copyAST(target), line));
            addChild(both, createAssignment(target, createNilLiteral(TYPE_POINTER, line), line));
            freeAST(node);
            return both;
        }
    }
    return node;
}

/* The declarations a constant sits in also declare a variable `name`. */
static bool pasDeclsAlsoHoldVar(AST *constDecl, const char *name) {
    AST *decls = constDecl ? constDecl->parent : NULL;
    for (int i = 0; decls && i < decls->child_count; i++) {
        AST *g = decls->children[i];
        if (!g || g->type != AST_VAR_DECL) continue;
        for (int j = 0; j < g->child_count; j++) {
            AST *v = g->children[j];
            if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return true;
        }
    }
    return false;
}

static AST *desugarNodeInner(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode);

static AST *desugarNode(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode) {
    if (!node) {
        return NULL;
    }
    if (astNoRoomFor(node)) {
        return node;
    }
    bool isLoop = node->type == AST_FOR_TO || node->type == AST_FOR_DOWNTO ||
                  node->type == AST_FOR_IN || node->type == AST_WHILE || node->type == AST_REPEAT;
    int savedInLoop = gTryNestingInLoop;
    if (isLoop) {
        gTryNestingInLoop = 0;
    }
    AST *result = desugarNodeInner(node, currentFunctionType, throwMode);
    gTryNestingInLoop = savedInLoop;
    return result;
}


/* Inside a method T.M, a bare call of another method of T (or of M itself)
 * is a call on the receiver, as in Free Pascal: `Push(x)` is
 * `myself^.Push(x)`. A local, a parameter or a routine declared inside the
 * method hides the method; a global routine of the same name does not. */
static bool pasDeclInside(AST *decl, AST *routine) {
    for (AST *p = decl; p; p = p->parent) {
        if (p == routine) return true;
    }
    return false;
}

/* The call's argument count fits the method's parameters (defaults
 * counted as optional). */
static bool pasCallFitsMethod(AST *call, AST *method) {
    int required = 0, total = 0;
    for (int i = 0; i < method->child_count; i++) {
        AST *p = method->children[i];
        if (!p || p->type != AST_VAR_DECL) continue;
        int names = p->child_count > 0 ? p->child_count : 1;
        total += names;
        if (!p->left) required += names;
    }
    return call->child_count >= required && call->child_count <= total;
}

static AST *routineBody(AST *routine) {
    return routine->type == AST_FUNCTION_DECL ? routine->extra : routine->right;
}

static void setRoutineBody(AST *routine, AST *body) {
    if (routine->type == AST_FUNCTION_DECL) setExtra(routine, body);
    else setRight(routine, body);
}

/* A routine inside a method takes the receiver from a variable of the
 * method's, __self, and captures that as any other: it may be kept, and
 * called when `myself` is another record. */
static PSCAL_THREAD_LOCAL int gInsideMethod = 0;         /* routines around the place that is being rewritten */
static PSCAL_THREAD_LOCAL const char *gMethodName = NULL; /* Record.Method */
static PSCAL_THREAD_LOCAL AST *gReceiverDecl = NULL;     /* __self, once one needs it */

static AST *pasReceiver(int line) {
    if (!gInsideMethod) return createVarRef("myself", TYPE_POINTER, NULL, line);
    if (!gReceiverDecl) {
        const char *method = gMethodName;
        char record[256];
        snprintf(record, sizeof(record), "%.*s", (int)(strrchr(method, '.') - method), method);
        AST *type = newASTNode(AST_POINTER_TYPE, NULL);
        setTypeAST(type, TYPE_POINTER);
        setRight(type, createVarRef(record, TYPE_RECORD, NULL, line));
        gReceiverDecl = newASTNode(AST_VAR_DECL, NULL);
        addChild(gReceiverDecl, createVarRef("__self", TYPE_POINTER, NULL, line));
        setRight(gReceiverDecl, type);
        gReceiverDecl->type_def = type;
        setTypeAST(gReceiverDecl, TYPE_POINTER);
    }
    return createVarRef("__self", TYPE_POINTER, gReceiverDecl->right, line);
}

/* Puts __self := myself at the start of the method whose block is `body`. */
static void declareReceiver(AST *body, int line) {
    AST *decls = getDeclsCompound(body), *code = body->child_count > 1 ? body->children[1] : NULL;
    if (!decls || !code) return;
    addChild(decls, gReceiverDecl);
    memmove(&decls->children[1], &decls->children[0], (size_t)(decls->child_count - 1) * sizeof(AST *));
    decls->children[0] = gReceiverDecl; /* the routines behind it use it */
    astListChanged(decls);
    AST *start = newASTNode(AST_COMPOUND, NULL);
    addChild(start, createAssignment(createVarRef("__self", TYPE_POINTER, gReceiverDecl->right, line),
                                     createVarRef("myself", TYPE_POINTER, NULL, line), line));
    addChild(start, code);
    body->children[1] = start;
    start->parent = body;
}

static AST *pasMyselfDeref(AST *recordType, int line) {
    AST *deref = newASTNode(AST_DEREFERENCE, NULL);
    setLeft(deref, pasReceiver(line));
    setTypeAST(deref, TYPE_RECORD);
    deref->type_def = recordType;
    return deref;
}

/* The bare name `node` in the method `routine` is a field of its record: only
 * what the routine declares itself hides one. */
static bool isMethodsField(AST *node, AST *routine, AST *recordType) {
    return node && node->token && findRecordFieldDecl(recordType, memberName(node)) &&
           !pasDeclInside(withLookupDecl(node), routine);
}

static AST *pasRewriteBareMethodCalls(AST *node, AST *routine, AST *recordType, const char *selfName) {
    if (!node || astNoRoomFor(node)) return NULL;
    /* Of a declaration only a variable's initial value and a nested routine's body are code. */
    if (node->type == AST_TYPE_DECL || node->type == AST_CONST_DECL) return node;
    if (node->type == AST_VAR_DECL) {
        AST *value = node->left ? pasRewriteBareMethodCalls(node->left, routine, recordType, selfName) : NULL;
        if (value != node->left) setLeft(node, value);
        return node;
    }
    if (node->type == AST_FUNCTION_DECL || node->type == AST_PROCEDURE_DECL) {
        for (int i = 0; i < node->child_count; i++) pasRewriteBareMethodCalls(node->children[i], routine, recordType, selfName);
        AST *body = routineBody(node);
        gInsideMethod++;
        AST *now = body ? pasRewriteBareMethodCalls(body, routine, recordType, selfName) : NULL;
        gInsideMethod--;
        if (now != body) setRoutineBody(node, now);
        return node;
    }
    if (node->type == AST_ADDR_OF && node->bare_name && isMethodsField(node->left, routine, recordType)) {
        node = withoutGuess(node);
    }
    if (node->type == AST_RECORD_LITERAL) {
        for (int i = 0; i < node->child_count; i++) {
            AST *field = node->children[i];
            if (!field || !field->right) continue;
            AST *value = pasRewriteBareMethodCalls(field->right, routine, recordType, selfName);
            if (value != field->right) setRight(field, value);
        }
        return node;
    }
    if ((node->type == AST_PROCEDURE_CALL || node->type == AST_VARIABLE) && !node->left &&
        node->token && node->token->value) {
        const char *name = node->token->value;
        /* Self in a method is the receiver, as myself^ is (Free Pascal's
         * advanced records), unless the routine declares a Self. */
        if (node->type == AST_VARIABLE && strcasecmp(name, "self") == 0) {
            AST *decl = withLookupDecl(node);
            if (!decl) {
                AST *deref = pasMyselfDeref(recordType, nodeLine(node));
                deref->parent = node->parent;
                freeAST(node);
                return deref;
            }
        }
        if (gInsideMethod && node->type == AST_VARIABLE && strcasecmp(name, "myself") == 0 && !withLookupDecl(node)) {
            AST *receiver = pasReceiver(nodeLine(node));
            receiver->parent = node->parent;
            freeAST(node);
            return receiver;
        }
        const char *member = memberName(node);
        if (isMethodsField(node, routine, recordType)) {
            node = asField(node, recordType, pasMyselfDeref(recordType, nodeLine(node)));
            if (node->type == AST_FIELD_ACCESS) return node;
            for (int i = 0; i < node->child_count; i++) {
                AST *arg = pasRewriteBareMethodCalls(node->children[i], routine, recordType, selfName);
                if (arg != node->children[i]) { node->children[i] = arg; arg->parent = node; }
            }
            return node;
        }
        bool isOwnResult = node->type == AST_VARIABLE && selfName && member && strcasecmp(member, selfName) == 0;
        AST *method = isOwnResult ? NULL : findRecordMethod(recordType, member);
        if (method && node->type == AST_PROCEDURE_CALL && !pasCallFitsMethod(node, method)) {
            method = NULL;   /* Assign(f, name) in a method named Assign(src): the routine */
        }
        if (method && !findRecordFieldDecl(recordType, member)) {
            AST *decl = withLookupDecl(node);
            if (!(decl && pasDeclInside(decl, routine))) {
                becomeMember(node);
                if (node->type == AST_PROCEDURE_CALL) {
                    setLeft(node, pasMyselfDeref(recordType, nodeLine(node)));
                    /* Intersect(o).IsEmpty: typed as the method's result. */
                    if (method->type == AST_FUNCTION_DECL && method->right &&
                        (node->var_type == TYPE_UNKNOWN || node->var_type == TYPE_VOID || !node->type_def)) {
                        node->var_type = method->right->var_type;
                        node->type_def = method->right->type_def ? method->right->type_def : method->right;
                    }
                } else {
                    AST *call = newASTNode(AST_PROCEDURE_CALL, node->token);
                    setLeft(call, pasMyselfDeref(recordType, nodeLine(node)));
                    call->parent = node->parent;
                    /* Typed as the method's result, so Twice.Eval(5) and
                     * Twice.k find the record's method and field. */
                    if (method->type == AST_FUNCTION_DECL && method->right) {
                        call->var_type = method->right->var_type;
                        call->type_def = method->right->type_def ? method->right->type_def : method->right;
                    }
                    freeAST(node);
                    return call;
                }
            }
        }
    }
    if (node->left) {
        AST *n = pasRewriteBareMethodCalls(node->left, routine, recordType, selfName);
        if (n != node->left) setLeft(node, n);
    }
    if (node->right) {
        AST *n = pasRewriteBareMethodCalls(node->right, routine, recordType, selfName);
        if (n != node->right) setRight(node, n);
    }
    if (node->extra) {
        AST *n = pasRewriteBareMethodCalls(node->extra, routine, recordType, selfName);
        if (n != node->extra) setExtra(node, n);
    }
    /* A loop counts in a variable, here in the field itself. */
    bool counts = node->type == AST_FOR_TO || node->type == AST_FOR_DOWNTO || node->type == AST_FOR_IN;
    for (int i = counts; i < node->child_count; i++) {
        if (!node->children[i]) continue;
        AST *n = pasRewriteBareMethodCalls(node->children[i], routine, recordType, selfName);
        if (n != node->children[i]) { astPutChild(node, i, n); n->parent = node; }
    }
    /* myself^.Twice or Self.Twice where Twice is a method without
     * parameters: a call of it, as the bare name is. */
    if (node->type == AST_FIELD_ACCESS && node->token && node->token->value && node->left &&
        node->left->type == AST_DEREFERENCE && node->left->left &&
        node->left->left->type == AST_VARIABLE && node->left->left->token &&
        node->left->left->token->value && (strcasecmp(node->left->left->token->value, "myself") == 0 ||
                                           strcmp(node->left->left->token->value, "__self") == 0) &&
        !findRecordFieldDecl(recordType, node->token->value)) {
        AST *method = findRecordMethod(recordType, node->token->value);
        if (method && pasCallFitsMethod(node, method)) {
            node->type = AST_PROCEDURE_CALL;
            if (method->type == AST_FUNCTION_DECL && method->right) {
                node->var_type = method->right->var_type;
                node->type_def = method->right->type_def ? method->right->type_def : method->right;
            } else {
                node->var_type = TYPE_VOID;
                node->type_def = NULL;
            }
        }
    }
    return node;
}

static void pasRewriteMethodBody(AST *routine) {
    if (!routine || !routine->token || !routine->token->value) return;
    AST *recordType = methodRecordType(routine);
    if (!recordType) return;
    AST *body = routineBody(routine);
    if (!body) return;
    gMethodName = routine->token->value;
    AST *now = pasRewriteBareMethodCalls(body, routine, recordType, routineOwnName(routine));
    if (now != body) setRoutineBody(routine, now);
    if (gReceiverDecl) declareReceiver(now, nodeLine(routine));
    gReceiverDecl = NULL;
}

/* A variable or parameter of an enclosing routine named `name`: it hides
 * a global constant of that name (`const N = 6;` and a local `n`). */
static bool pasRoutineDeclaresVar(const char *name, AST *node) {
    for (AST *p = node; p; p = p->parent) {
        if (p->type != AST_FUNCTION_DECL && p->type != AST_PROCEDURE_DECL) continue;
        for (int i = 0; i < p->child_count; i++) {
            AST *g = p->children[i];
            if (!g || g->type != AST_VAR_DECL) continue;
            for (int j = 0; j < g->child_count; j++) {
                AST *v = g->children[j];
                if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return true;
            }
        }
        AST *block = (p->type == AST_FUNCTION_DECL) ? p->extra : p->right;
        AST *decls = (block && block->type == AST_BLOCK && block->child_count > 0) ? block->children[0] : NULL;
        for (int i = 0; decls && i < decls->child_count; i++) {
            AST *g = decls->children[i];
            if (!g) continue;
            if (g->type == AST_CONST_DECL) {
                if (g->token && g->token->value && strcasecmp(g->token->value, name) == 0) return false;
                continue;
            }
            if (g->type != AST_VAR_DECL) continue;
            for (int j = 0; j < g->child_count; j++) {
                AST *v = g->children[j];
                if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return true;
            }
        }
    }
    return false;
}

static AST *desugarNodeInner(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode) {
    if (node->type == AST_ASSIGN || node->type == AST_ARRAY_ACCESS ||
        node->type == AST_FIELD_ACCESS || node->type == AST_PROCEDURE_CALL) {
        node = pasRewriteStringList(node);
        if (node->type == AST_NOOP) {
            return node;
        }
        node = pasRewritePredefinedPointerCast(node);
    }
    if (node->type == AST_TRY) {
        return desugarTryNode(node, currentFunctionType, throwMode);
    }

    if (node->type == AST_THROW) {
        return desugarThrowNode(node, currentFunctionType, throwMode);
    }

    /* A constant cannot be assigned. A write used to compile and change
     * nothing (reads kept the declared value). A typed constant outside a
     * routine is a variable by now (Free Pascal's {$J+}). */
    if (node->type == AST_ASSIGN && node->left && !(node->parent && node->parent->type == AST_RECORD_LITERAL)) {
        AST *base = node->left;
        while (base && (base->type == AST_ARRAY_ACCESS || base->type == AST_FIELD_ACCESS) && base->left) {
            base = base->left;
        }
        if (base && base->type == AST_VARIABLE && base->token && base->token->value) {
            AST *decl = withLookupDecl(base);
            if (decl && decl->type == AST_CONST_DECL &&
                !pasRoutineDeclaresVar(base->token->value, node)) {
                if (decl->right) {
                    fprintf(stderr,
                            "%s: Cannot assign to typed constant '%s' declared in a routine: Free Pascal "
                            "keeps such a constant between calls, which PSCAL does not. Use a global variable.\n",
                            pscalLineName(nodeLine(node)), base->token->display ? base->token->display : base->token->value);
                } else if (pasDeclsAlsoHoldVar(decl, base->token->value)) {
                    /* const N = 7; var n: Integer; -- one name twice, as
                     * Free Pascal's "Duplicate identifier" says. */
                    fprintf(stderr, "%s: Duplicate identifier '%s': it is declared both as a constant and as a "
                                    "variable (names do not differ by case).\n",
                            pscalLineName(nodeLine(decl)), base->token->display ? base->token->display : base->token->value);
                } else {
                    fprintf(stderr, "%s: Cannot assign to constant '%s'.\n",
                            pscalLineName(nodeLine(node)), base->token->display ? base->token->display : base->token->value);
                }
                pascal_semantic_error_count++;
                return node;
            }
        }
    }

    /* FindFirst(Path, Attr, Rec), FindNext(Rec) and FindClose(Rec) are the unit's whose record it is: SysUtils'
     * TSearchRec or Dos' SearchRec. PSCAL's own FindFirst(Dir) and FindNext give back names. */
    const char *of_unit = node->type == AST_PROCEDURE_CALL && node->left && node->left->type == AST_VARIABLE &&
                          node->left->token && node->left->token->value ? node->left->token->value : NULL;
    if (of_unit && strcasecmp(of_unit, "sysutils") != 0 && strcasecmp(of_unit, "dos") != 0) of_unit = NULL;
    if (node->type == AST_PROCEDURE_CALL && (!node->left || of_unit) && node->token && node->token->value &&
        ((strcasecmp(node->token->value, "findfirst") == 0 && node->child_count >= 2) ||
         (strcasecmp(node->token->value, "findnext") == 0 && node->child_count == 1 &&
          node->children[0] && node->children[0]->var_type == TYPE_RECORD) ||
         (strcasecmp(node->token->value, "findclose") == 0 && node->child_count == 1)) &&
        (of_unit || !findStaticDeclarationInAST(node->token->value, node, gProgramRoot))) {
        AST *last = node->children[node->child_count - 1];
        AST *record = last && last->type_def ? resolveTypeAliasLocal(last->type_def) : NULL;
        const char *plain = strcasecmp(node->token->value, "findfirst") == 0 ? "First"
                            : strcasecmp(node->token->value, "findnext") == 0 ? "Next" : "Close";
        const bool counts = node->child_count == (plain[0] == 'F' ? 3 : 1);
        char unit = 0;
        if (counts && record && record->type == AST_RECORD_TYPE && findRecordFieldDecl(record, "_names"))
            unit = findRecordFieldDecl(record, "mode") ? 's' : 'd';
        if (unit) {
            char name[24];
            snprintf(name, sizeof(name), "_%cfind%s", unit, plain);
            toLowerString(name);
            Token *renamed = newToken(TOKEN_IDENTIFIER, name, nodeLine(node), 0);
            AST *call = newASTNode(AST_PROCEDURE_CALL, renamed);
            freeToken(renamed);
            for (int i = 0; i < node->child_count; i++) {
                addChild(call, node->children[i]);
                node->children[i] = NULL;
            }
            node->child_count = 0;
            call->parent = node->parent;
            freeAST(node);
            return call;
        }
        fprintf(stderr,
                "%s: %s takes a search record of the unit SysUtils (TSearchRec) or Dos (SearchRec). "
                "PSCAL's own FindFirst(Dir) gives the first name in a directory and FindNext "
                "the next ('' at the end).\n",
                pscalLineName(nodeLine(node)),
                strcasecmp(node->token->value, "findfirst") == 0 ? "FindFirst"
                : strcasecmp(node->token->value, "findnext") == 0 ? "FindNext" : "FindClose");
        pascal_semantic_error_count++;
        return node;
    }

    /* Names Free Pascal's system unit has and the program did not declare
     * (a declared one has its type by now). */
    if (node->type == AST_VARIABLE && node->token && node->token->value &&
        (node->var_type == TYPE_UNKNOWN || node->var_type == TYPE_VOID) &&
        !node->left && !node->right && node->child_count == 0) {
        const char *name = node->token->value;
        if (strcasecmp(name, "MaxInt") == 0 || strcasecmp(name, "MaxLongint") == 0) {
            AST *literal = createNumberLiteral(2147483647LL, TYPE_INTEGER, nodeLine(node));
            freeAST(node);
            return literal;
        }
        if (strcasecmp(name, "StdInputHandle") == 0 || strcasecmp(name, "StdOutputHandle") == 0 ||
            strcasecmp(name, "StdErrorHandle") == 0) {
            long long h = strcasecmp(name, "StdInputHandle") == 0 ? 0
                        : strcasecmp(name, "StdOutputHandle") == 0 ? 1 : 2;
            AST *literal = createNumberLiteral(h, TYPE_INTEGER, nodeLine(node));
            freeAST(node);
            return literal;
        }
        /* The line break Writeln writes: one LF on the hosts PSCAL runs on,
         * as in Free Pascal on Linux and macOS. */
        if (strcasecmp(name, "LineEnding") == 0 || strcasecmp(name, "sLineBreak") == 0) {
            AST *literal = createStringLiteral("\n", TYPE_STRING, nodeLine(node));
            freeAST(node);
            return literal;
        }
        /* System's path constants on Unix. */
        if (strcasecmp(name, "DirectorySeparator") == 0 || strcasecmp(name, "PathSeparator") == 0 ||
            strcasecmp(name, "AllFilesMask") == 0) {
            const char *text = strcasecmp(name, "DirectorySeparator") == 0 ? "/"
                             : strcasecmp(name, "PathSeparator") == 0 ? ":" : "*";
            AST *literal = createStringLiteral(text, strcasecmp(name, "AllFilesMask") == 0 ? TYPE_STRING : TYPE_CHAR, nodeLine(node));
            freeAST(node);
            return literal;
        }
        if (strcasecmp(name, "ErrOutput") == 0) {
            AST *err = createVarRef("stderr", TYPE_FILE, NULL, nodeLine(node));
            freeAST(node);
            return err;
        }
        /* SysUtils' FormatSettings: in Free Pascal it is DefaultFormatSettings
         * under a second name (`absolute`), so it is read as that variable. */
        if (strcasecmp(name, "FormatSettings") == 0 && lookupGlobalSymbol("defaultformatsettings")) {
            AST *fsType = lookupType("tformatsettings");
            if (fsType) {
                AST *ref = createVarRef("defaultformatsettings", TYPE_RECORD, fsType, nodeLine(node));
                ref->parent = node->parent;
                freeAST(node);
                return ref;
            }
        }
        /* SysUtils' DecimalSeparator, ShortDateFormat, ...: in Free Pascal
         * each is `absolute` the field of FormatSettings, so a write to
         * one is a write to the settings the routines follow. */
        {
            static const char *const kFormatSettingsFields[] = {
                "CurrencyFormat", "NegCurrFormat", "ThousandSeparator", "DecimalSeparator",
                "CurrencyDecimals", "DateSeparator", "TimeSeparator", "ListSeparator",
                "CurrencyString", "ShortDateFormat", "LongDateFormat", "TimeAMString",
                "TimePMString", "ShortTimeFormat", "LongTimeFormat", "ShortMonthNames",
                "LongMonthNames", "ShortDayNames", "LongDayNames", "TwoDigitYearCenturyWindow",
                NULL
            };
            bool isField = false;
            for (int k = 0; kFormatSettingsFields[k]; k++) {
                if (strcasecmp(name, kFormatSettingsFields[k]) == 0) { isField = true; break; }
            }
            AST *fsType = isField && lookupGlobalSymbol("defaultformatsettings") ? lookupType("tformatsettings") : NULL;
            AST *fieldDecl = fsType ? findRecordFieldDecl(fsType, name) : NULL;
            if (fieldDecl) {
                AST *fieldAccess = newASTNode(AST_FIELD_ACCESS, node->token);
                setLeft(fieldAccess, createVarRef("defaultformatsettings", TYPE_RECORD, fsType, nodeLine(node)));
                setTypeAST(fieldAccess, fieldDecl->var_type);
                fieldAccess->type_def = fieldDecl->right;
                fieldAccess->parent = node->parent;
                freeAST(node);
                return fieldAccess;
            }
        }
    }
    /* GetDir(Drive, S) (System): S becomes the current directory; Unix has
     * no drives, so Drive is not looked at, as in Free Pascal there. */
    if (node->type == AST_PROCEDURE_CALL && !node->left && node->token && node->token->value &&
        strcasecmp(node->token->value, "getdir") == 0 && node->child_count == 2 &&
        node->children[1] && !lookupProcedure("getdir")) {
        int line = nodeLine(node);
        AST *target = node->children[1];
        node->children[1] = NULL;
        Token *tok = newToken(TOKEN_IDENTIFIER, "getcurrentdir", line, 0);
        AST *call = newASTNode(AST_PROCEDURE_CALL, tok);
        freeToken(tok);
        setTypeAST(call, TYPE_STRING);
        AST *assign = createAssignment(target, call, line);
        assign->parent = node->parent;
        freeAST(node);
        return assign;
    }
    /* UniqueString(s): Free Pascal gives s a copy of its own when it shares
     * its text. A PSCAL string is copied before any write that would be
     * seen through another reference (s[i] := c, @s[i], PChar(s)), so there
     * is nothing left to do. */
    if (node->type == AST_PROCEDURE_CALL && !node->left && node->token && node->token->value &&
        strcasecmp(node->token->value, "uniquestring") == 0 && node->child_count == 1 &&
        !lookupProcedure("uniquestring")) {
        AST *noop = newASTNode(AST_NOOP, NULL);
        freeAST(node);
        return noop;
    }
    /* Inc(Byte(c)) / Dec(Word(x)): Free Pascal steps the variable through an
     * ordinal cast of it; the step is the variable's own. */
    if (node->type == AST_PROCEDURE_CALL && !node->left && node->token && node->token->value &&
        (strcasecmp(node->token->value, "inc") == 0 || strcasecmp(node->token->value, "dec") == 0) &&
        node->child_count >= 1 && node->children[0]) {
        AST *cast = node->children[0];
        static const char *const kOrdinalCasts[] = {
            "byte", "shortint", "smallint", "word", "integer", "longint", "longword",
            "cardinal", "dword", "int64", "qword", "uint64", "int8", "uint8", "int16",
            "uint16", "int32", "uint32", "char", "ansichar", NULL
        };
        bool isCast = false;
        if (cast->type == AST_PROCEDURE_CALL && !cast->left && cast->child_count == 1 &&
            cast->token && cast->token->value) {
            for (int k = 0; kOrdinalCasts[k]; k++) {
                if (strcasecmp(cast->token->value, kOrdinalCasts[k]) == 0) { isCast = true; break; }
            }
        }
        AST *inner = isCast ? cast->children[0] : NULL;
        if (inner && (inner->type == AST_VARIABLE || inner->type == AST_ARRAY_ACCESS ||
                      inner->type == AST_FIELD_ACCESS || inner->type == AST_DEREFERENCE)) {
            cast->children[0] = NULL;
            cast->child_count = 0;
            inner->parent = node;
            node->children[0] = inner;
            freeAST(cast);
        }
    }
    if (gExitCodeDeclared && node->type == AST_PROCEDURE_CALL && node->child_count == 0 &&
        node->token && node->token->value && strcasecmp(node->token->value, "halt") == 0) {
        /* Halt with no status ends the program with ExitCode. */
        addChild(node, createVarRef("exitcode", TYPE_INTEGER, NULL, nodeLine(node)));
    }

    if (node->type == AST_FUNCTION_DECL) {
        if (node->left) {
            AST *newLeft = desugarNode(node->left, currentFunctionType, THROW_MODE_RETURN);
            if (newLeft != node->left) {
                setLeft(node, newLeft);
            }
        }
        if (node->right) {
            AST *newRight = desugarNode(node->right, currentFunctionType, THROW_MODE_RETURN);
            if (newRight != node->right) {
                setRight(node, newRight);
            }
        }
        if (node->extra) {
            AST *newExtra = desugarNode(node->extra, node->var_type, THROW_MODE_RETURN);
            if (newExtra != node->extra) {
                setExtra(node, newExtra);
            }
        }
    } else if (node->type == AST_PROCEDURE_DECL) {
        if (node->left) {
            AST *newLeft = desugarNode(node->left, currentFunctionType, THROW_MODE_RETURN);
            if (newLeft != node->left) {
                setLeft(node, newLeft);
            }
        }
        if (node->right) {
            AST *newRight = desugarNode(node->right, TYPE_VOID, THROW_MODE_RETURN);
            if (newRight != node->right) {
                setRight(node, newRight);
            }
        }
        if (node->extra) {
            AST *newExtra = desugarNode(node->extra, currentFunctionType, THROW_MODE_RETURN);
            if (newExtra != node->extra) {
                setExtra(node, newExtra);
            }
        }
    } else {
        if (node->left) {
            AST *newLeft = desugarNode(node->left, currentFunctionType, throwMode);
            if (newLeft != node->left) {
                setLeft(node, newLeft);
            }
        }
        if (node->right) {
            AST *newRight = desugarNode(node->right, currentFunctionType, throwMode);
            if (newRight != node->right) {
                setRight(node, newRight);
            }
        }
        if (node->extra) {
            AST *newExtra = desugarNode(node->extra, currentFunctionType, throwMode);
            if (newExtra != node->extra) {
                setExtra(node, newExtra);
            }
        }
    }

    for (int i = 0; i < node->child_count; i++) {
        AST *child = node->children[i];
        if (!child) {
            continue;
        }
        AST *newChild = desugarNode(child, currentFunctionType, throwMode);
        if (newChild != child) {
            astPutChild(node, i, newChild);
            if (newChild) {
                newChild->parent = node;
            }
        }
    }

    if (node->type == AST_FOR_IN) {
        return desugarForInNode(node);
    }

    if (gTryNesting > 0 && node->type == AST_PROCEDURE_CALL && node->child_count == 0 &&
        node->token && node->token->value && strcasecmp(node->token->value, "exit") == 0) {
        AST *leaving = newASTNode(AST_COMPOUND, NULL);
        appendTryLeaves(leaving, gTryNesting, node, currentFunctionType);
        addChild(leaving, node);
        return leaving;
    }

    /* Exit(Value) sets the result first, then leaves the try bodies (a
     * finally part runs and sees the result), then returns. */
    if (gTryNesting > 0 && node->type == AST_PROCEDURE_CALL && node->child_count == 1 &&
        currentFunctionType != TYPE_VOID && currentFunctionType != TYPE_UNKNOWN &&
        node->token && node->token->value && strcasecmp(node->token->value, "exit") == 0 &&
        node->children[0]) {
        int line = nodeLine(node);
        AST *value = node->children[0];
        node->children[0] = NULL;
        node->child_count = 0;
        AST *leaving = newASTNode(AST_COMPOUND, NULL);
        addChild(leaving, createAssignment(createVarRef("result", currentFunctionType, NULL, line),
                                           value, line));
        appendTryLeaves(leaving, gTryNesting, node, currentFunctionType);
        addChild(leaving, node);
        return leaving;
    }

    if (gTryNestingInLoop > 0 && (node->type == AST_BREAK || node->type == AST_CONTINUE)) {
        AST *leaving = newASTNode(AST_COMPOUND, NULL);
        appendTryLeaves(leaving, gTryNestingInLoop, node, currentFunctionType);
        addChild(leaving, node);
        return leaving;
    }

    return node;
}

/* ---- for x in c do ----
 *
 * Lowered here, where c's type is known, to a counted loop the compiler
 * already has:
 *   array   for i := Low(c) to High(c) do begin x := c[i]; body end
 *   string  for i := 1 to Length(c) do begin x := c[i]; body end
 *   set     for x := <first> to <last> of x's type do if x in c then body
 * i is a hidden variable of the enclosing routine (or of the program). An
 * array is read in place, so it must be something that can be indexed. A
 * string or a set is taken once, into a hidden variable, as in Free Pascal:
 * what the body does to it later changes nothing for the loop. */
static PSCAL_THREAD_LOCAL int gForInCounter = 0;

static AST *createCall(const char *name, AST *arg, VarType type, int line) {
    Token *tok = newToken(TOKEN_IDENTIFIER, name, line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, tok);
    freeToken(tok);
    if (arg) {
        addChild(call, arg);
    }
    setTypeAST(call, type);
    return call;
}

static AST *forInScopeDecls(AST *node) {
    for (AST *curr = node ? node->parent : NULL; curr; curr = curr->parent) {
        if (curr->type == AST_FUNCTION_DECL || curr->type == AST_PROCEDURE_DECL) {
            AST *block = (curr->type == AST_FUNCTION_DECL) ? curr->extra : curr->right;
            return getDeclsCompound(block);
        }
    }
    return getDeclsCompound(gDesugarRoot);
}

static bool forInDeclareHidden(AST *decls, const char *name, VarType type, AST *declared, int line) {
    AST *typeNode = cloneTypeForVar(type, declared, line);
    if (!decls || !typeNode) {
        if (typeNode) freeAST(typeNode);
        return false;
    }
    AST *decl = newASTNode(AST_VAR_DECL, NULL);
    Token *tok = newToken(TOKEN_IDENTIFIER, name, line, 0);
    AST *var = newASTNode(AST_VARIABLE, tok);
    freeToken(tok);
    setTypeAST(var, type);
    addChild(decl, var);
    setRight(decl, typeNode);
    decl->type_def = typeNode;
    setTypeAST(decl, type);
    addChild(decls, decl);
    return true;
}

static AST *forInError(AST *node, const char *msg) {
    fprintf(stderr, "%s: Type error: %s\n", pscalLineName(nodeLine(node)), msg);
    pascal_semantic_error_count++;
    freeAST(node);
    return newASTNode(AST_NOOP, NULL);
}

static bool listHasReal(const AST *list) {
    for (int i = 0; i < list->child_count; i++) {
        if (list->children[i] && isRealType(list->children[i]->var_type)) return true;
    }
    return false;
}

static bool forInSetBounds(AST *loopVar, AST *collection, int line, AST **first, AST **last) {
    VarType vt = loopVar->var_type;
    /* A subrange variable (`wd: Mon..Fri`) is walked over its own range. */
    AST *declared = resolveTypeAliasLocal(loopVar->type_def);
    if (declared && declared->type == AST_TYPE_DECL && declared->left) {
        declared = resolveTypeAliasLocal(declared->left);
    }
    if (declared && declared->type == AST_SUBRANGE && declared->left && declared->right &&
        !isIntegerFamilyType(vt) && vt != TYPE_CHAR) {
        *first = copyAST(declared->left);
        *last = copyAST(declared->right);
        return *first && *last;
    }
    if (vt == TYPE_ENUM) {
        AST *enumType = declared;
        if (!enumType || enumType->type != AST_ENUM_TYPE || enumType->child_count < 1) {
            return false;
        }
        AST *lo = enumType->children[0];
        AST *hi = enumType->children[enumType->child_count - 1];
        if (!lo || !hi || !lo->token || !hi->token) {
            return false;
        }
        *first = createVarRef(lo->token->value, TYPE_ENUM, enumType, line);
        *last = createVarRef(hi->token->value, TYPE_ENUM, enumType, line);
        return true;
    }
    if (vt == TYPE_CHAR) {
        *first = createCall("chr", createNumberLiteral(0, TYPE_INTEGER, line), TYPE_CHAR, line);
        *last = createCall("chr", createNumberLiteral(255, TYPE_INTEGER, line), TYPE_CHAR, line);
        return true;
    }
    if (vt == TYPE_BOOLEAN) {
        *first = createBooleanLiteral(false, line);
        *last = createBooleanLiteral(true, line);
        return true;
    }
    if (isIntegerFamilyType(vt)) {
        /* `set of 10..2000` is walked over its own range; a set whose type
         * names no range (a constructor such as [3, 1, 2]) over 0..255. */
        AST *setType = resolveTypeAliasLocal(collection ? collection->type_def : NULL);
        if (setType && setType->type == AST_TYPE_DECL && setType->left) {
            setType = resolveTypeAliasLocal(setType->left);
        }
        AST *base = (setType && setType->var_type == TYPE_SET) ? resolveTypeAliasLocal(setType->right) : NULL;
        if (base && base->type == AST_TYPE_DECL && base->left) {
            base = resolveTypeAliasLocal(base->left);
        }
        if (base && base->type == AST_SUBRANGE && base->left && base->right) {
            *first = copyAST(base->left);
            *last = copyAST(base->right);
            return *first && *last;
        }
        /* A constructor's constant members widen 0..255 to take them in:
         * `for k in [-5, 0, 400]` goes through -5, 0 and 400. */
        long long lo = 0, hi = 255;
        if (collection && collection->type == AST_SET) {
            for (int i = 0; i < collection->child_count; i++) {
                AST *m = collection->children[i];
                if (!m) continue;
                AST *ends[2] = { m->type == AST_SUBRANGE ? m->left : m, m->type == AST_SUBRANGE ? m->right : m };
                for (int e = 0; e < 2; e++) {
                    Value v = evaluateCompileTimeValue(ends[e]);
                    if (IS_INTLIKE(v)) {
                        long long x = AS_INTEGER(v);
                        if (x < lo) lo = x;
                        if (x > hi) hi = x;
                    }
                    freeValue(&v);
                }
            }
        }
        if (hi - lo > 65535) {
            fprintf(stderr,
                    "%s: Type error: FOR ... IN over a set constructor whose members span %lld..%lld; "
                    "PSCAL walks a set constructor's range and takes at most 65536 values. "
                    "Use an array constant for numbers this far apart.\n",
                    pscalLineName(line), lo, hi);
            pascal_semantic_error_count++;
        }
        *first = createNumberLiteral(lo, TYPE_INTEGER, line);
        *last = createNumberLiteral(hi, TYPE_INTEGER, line);
        return true;
    }
    return false;
}

/* `x := element`, with which the body of `for x in ...` begins: under the
 * switches of the statement, for `{$R+}`. `type` is the element's own, NULL
 * where it is the variable's. */
static AST *forInTake(AST *node, AST *loopVar, AST *element, AST *type, int line) {
    AST *resolved = withResolvedType(type);
    bool known = resolved && resolved->var_type != TYPE_VOID && resolved->var_type != TYPE_UNKNOWN;
    setTypeAST(element, known ? resolved->var_type : loopVar->var_type);
    if (known) element->type_def = type;
    AST *take = createAssignment(loopVar, element, line);
    take->pas_checks = node->pas_checks;
    return take;
}

static AST *desugarForInNode(AST *node) {
    if (astNoRoomFor(node)) return node;
    int line = nodeLine(node);
    AST *loopVar = (node->child_count > 0) ? node->children[0] : NULL;
    AST *collection = node->left;
    AST *body = node->extra;
    if (!loopVar || !collection || !body) {
        return forInError(node, "FOR ... IN is incomplete.");
    }

    if (pasExprIsStringList(collection)) {
        /* As Free Pascal's TStrings enumerator: the count is read again
         * before each step, and the index moves on before the body runs. */
        AST *decls = forInScopeDecls(node);
        char indexName[48];
        snprintf(indexName, sizeof(indexName), "__forin_index_%d", ++gForInCounter);
        if (!forInDeclareHidden(decls, indexName, TYPE_INTEGER, NULL, line)) {
            return forInError(node, "FOR ... IN is not supported here.");
        }
        node->left = NULL;
        AST *init = createAssignment(createVarRef(indexName, TYPE_INTEGER, NULL, line),
                                     createNumberLiteral(0, TYPE_INTEGER, line), line);
        AST *test = createBinary(TOKEN_LESS, "<", createVarRef(indexName, TYPE_INTEGER, NULL, line),
                                 pasStringListCall(copyAST(collection), "PscGetCount", TYPE_INTEGER, line), line);
        setTypeAST(test, TYPE_BOOLEAN);
        AST *get = pasStringListCall(collection, "PscGet", TYPE_STRING, line);
        addChild(get, createVarRef(indexName, TYPE_INTEGER, NULL, line));
        AST *loopBody = newASTNode(AST_COMPOUND, NULL);
        addChild(loopBody, createAssignment(loopVar, get, line));
        addChild(loopBody, createCallStatement("inc", createVarRef(indexName, TYPE_INTEGER, NULL, line), line));
        addChild(loopBody, body);
        AST *loop = newASTNode(AST_WHILE, NULL);
        setLeft(loop, test);
        setRight(loop, loopBody);
        AST *both = newASTNode(AST_COMPOUND, NULL);
        addChild(both, init);
        addChild(both, loop);
        node->extra = NULL; node->children[0] = NULL; node->child_count = 0;
        freeAST(node);
        return both;
    }

    VarType ct = collection->var_type;
    if (ct != TYPE_ARRAY && ct != TYPE_SET && ct != TYPE_STRING && ct != TYPE_UNICODE_STRING) {
        /* What an `absolute` variable stands for: it has a declared type and
         * nothing more yet. */
        AST *declared = withTargetDeclaredType(collection, 0);
        AST *resolved = resolveTypeAliasLocal(declared);
        if (resolved && resolved->type == AST_TYPE_DECL && resolved->left) resolved = resolveTypeAliasLocal(resolved->left);
        VarType dt = resolved ? resolved->var_type : TYPE_VOID;
        if (resolved && resolved->type == AST_ARRAY_TYPE && dt != TYPE_SET) dt = TYPE_ARRAY; /* a set's node is one too */
        if (dt == TYPE_ARRAY || dt == TYPE_SET || dt == TYPE_STRING || dt == TYPE_UNICODE_STRING) {
            collection->type_def = declared;
            setTypeAST(collection, dt);
            ct = dt;
        }
    }
    bool isString = (ct == TYPE_STRING || ct == TYPE_UNICODE_STRING);
    /* for x in T do, T a subrange or enumerated type (Free Pascal): every
     * value of T in order, for x := Low(T) to High(T) do. */
    if (ct != TYPE_ARRAY && ct != TYPE_SET && !isString && collection->type == AST_VARIABLE &&
        collection->token && collection->token->value && !withLookupDecl(collection)) {
        AST *t = lookupType(collection->token->value);
        t = resolveTypeAliasLocal(t);
        if (t && t->type == AST_TYPE_DECL && t->left) t = resolveTypeAliasLocal(t->left);
        AST *first = NULL, *last = NULL;
        if (t && t->type == AST_SUBRANGE && t->left && t->right) {
            first = copyAST(t->left);
            last = copyAST(t->right);
        } else if (t && t->type == AST_ENUM_TYPE && t->child_count > 0 &&
                   t->children[0] && t->children[0]->token &&
                   t->children[t->child_count - 1] && t->children[t->child_count - 1]->token) {
            first = createVarRef(t->children[0]->token->value, TYPE_ENUM, t, line);
            last = createVarRef(t->children[t->child_count - 1]->token->value, TYPE_ENUM, t, line);
        }
        if (first && last) {
            AST *loop = newASTNode(AST_FOR_TO, NULL);
            setLeft(loop, first);
            setRight(loop, last);
            setExtra(loop, body);
            addChild(loop, loopVar);
            node->extra = NULL; node->children[0] = NULL; node->child_count = 0;
            freeAST(node);
            return loop;
        }
        if (first) freeAST(first);
        if (last) freeAST(last);
    }
    if (ct != TYPE_ARRAY && ct != TYPE_SET && !isString) {
        return forInError(node, "FOR ... IN needs an array, a set or a string to go through.");
    }

    if (collection->type == AST_SET && collection->child_count > 0 &&
        (isPascalStringType(loopVar->var_type) || (isRealType(loopVar->var_type) && listHasReal(collection)) ||
         loopVar->var_type == TYPE_RECORD || loopVar->var_type == TYPE_POINTER)) {
        /* for s in ['a', 'bc']: no set can hold those, so it is an array. [1, 2] stays a set. */
        AST *type = newASTNode(AST_ARRAY_TYPE, NULL);
        setTypeAST(type, TYPE_ARRAY);
        setRight(type, loopVar->type_def ? copyAST(loopVar->type_def)
                       : createVarRef(isRealType(loopVar->var_type) ? "double" : "string", loopVar->var_type, NULL, line));
        pascalGiveArrayType(collection, type);
        if (collection->type != AST_SET) ct = TYPE_ARRAY;
    }

    if (ct == TYPE_SET) {
        AST *first = NULL, *last = NULL;
        if (!forInSetBounds(loopVar, collection, line, &first, &last)) {
            return forInError(node, "FOR ... IN over a set needs a loop variable of an enumerated type, Char, Boolean or an integer type.");
        }
        char holdName[48];
        snprintf(holdName, sizeof(holdName), "__forin_set_%d", ++gForInCounter);
        AST *setType = withResolvedType(collection->type_def);
        setType = setType && setType->var_type == TYPE_SET ? collection->type_def : NULL;
        if (!forInDeclareHidden(forInScopeDecls(node), holdName, TYPE_SET, setType, line)) {
            return forInError(node, "FOR ... IN is not supported here.");
        }
        AST *both = newASTNode(AST_COMPOUND, NULL);
        addChild(both, createAssignment(createVarRef(holdName, TYPE_SET, setType, line), collection, line));
        collection = createVarRef(holdName, TYPE_SET, setType, line);
        Token *inTok = newToken(TOKEN_IN, "in", line, 0);
        AST *test = newASTNode(AST_BINARY_OP, inTok);
        freeToken(inTok);
        setLeft(test, copyAST(loopVar));
        setRight(test, collection);
        setTypeAST(test, TYPE_BOOLEAN);
        AST *ifNode = newASTNode(AST_IF, NULL);
        setLeft(ifNode, test);
        setRight(ifNode, body);
        AST *loop = newASTNode(AST_FOR_TO, NULL);
        setLeft(loop, first);
        setRight(loop, last);
        setExtra(loop, ifNode);
        addChild(loop, loopVar);
        node->left = NULL; node->extra = NULL; node->children[0] = NULL; node->child_count = 0;
        freeAST(node);
        addChild(both, loop);
        return both;
    }

    bool indexable = (collection->type == AST_VARIABLE || collection->type == AST_FIELD_ACCESS ||
                      collection->type == AST_ARRAY_ACCESS || collection->type == AST_DEREFERENCE);
    if (ct == TYPE_ARRAY && !indexable) {
        /* for x in F(3), for x in a + b: the array is worked out once, before the loop. */
        char arrayName[48];
        snprintf(arrayName, sizeof(arrayName), "__forin_array_%d", ++gForInCounter);
        AST *type = collection->type_def;
        AST *callee = !type && collection->type == AST_PROCEDURE_CALL ? pasCallParams(collection) : NULL;
        if (callee && callee->type == AST_FUNCTION_DECL) type = callee->right;
        if (!type || !forInDeclareHidden(forInScopeDecls(node), arrayName, TYPE_ARRAY, type, line)) {
            return forInError(node, "FOR ... IN over an array needs a variable, a field or an element, not a computed value.");
        }
        AST *both = newASTNode(AST_COMPOUND, NULL);
        both->parent = node->parent;
        node->left = NULL;
        addChild(both, createAssignment(createVarRef(arrayName, TYPE_ARRAY, type, line), collection, line));
        setLeft(node, createVarRef(arrayName, TYPE_ARRAY, type, line));
        addChild(both, desugarForInNode(node));
        return both;
    }
    if (ct == TYPE_ARRAY) {
        AST *arrType = resolveTypeAliasLocal(collection->type_def);
        if (arrType && arrType->type == AST_TYPE_DECL && arrType->left) {
            arrType = resolveTypeAliasLocal(arrType->left);
        }
        /* An array of arrays walked with a variable of the inner element
         * type visits every element, row by row, as in Free Pascal:
         * for __i := Low(c) to High(c) do for x in c[__i] do body. */
        AST *elemType = NULL;
        if (arrType && arrType->type == AST_ARRAY_TYPE) {
            elemType = arrType->child_count > 1 ? pascalRowType(arrType, 1) : resolveTypeAliasLocal(arrType->right);
        }
        if (elemType && elemType->type == AST_TYPE_DECL && elemType->left) {
            elemType = resolveTypeAliasLocal(elemType->left);
        }
        if (elemType && elemType->type == AST_ARRAY_TYPE && loopVar->var_type != TYPE_ARRAY &&
            loopVar->var_type != TYPE_UNKNOWN && loopVar->var_type != TYPE_VOID) {
            AST *decls = forInScopeDecls(node);
            char indexName[48];
            snprintf(indexName, sizeof(indexName), "__forin_index_%d", ++gForInCounter);
            if (!forInDeclareHidden(decls, indexName, TYPE_INTEGER, NULL, line)) {
                return forInError(node, "FOR ... IN is not supported here.");
            }
            node->left = NULL;
            AST *row = newASTNode(AST_ARRAY_ACCESS, NULL);
            setLeft(row, collection);
            addChild(row, createVarRef(indexName, TYPE_INTEGER, NULL, line));
            setTypeAST(row, TYPE_ARRAY);
            row->type_def = arrType->child_count > 1 ? elemType : arrType->right;
            AST *inner = newASTNode(AST_FOR_IN, NULL);
            inner->pas_checks = node->pas_checks;
            addChild(inner, loopVar);
            setLeft(inner, row);
            setExtra(inner, body);
            node->extra = NULL; node->children[0] = NULL; node->child_count = 0;
            AST *innerLoop = desugarForInNode(inner);
            AST *loop = newASTNode(AST_FOR_TO, NULL);
            setLeft(loop, createCall("low", copyAST(collection), TYPE_INTEGER, line));
            setRight(loop, createCall("high", copyAST(collection), TYPE_INTEGER, line));
            setExtra(loop, innerLoop);
            addChild(loop, createVarRef(indexName, TYPE_INTEGER, NULL, line));
            freeAST(node);
            return loop;
        }
    }

    AST *decls = forInScopeDecls(node);
    char indexName[48];
    int id = ++gForInCounter;
    snprintf(indexName, sizeof(indexName), "__forin_index_%d", id);
    if (!forInDeclareHidden(decls, indexName, TYPE_INTEGER, NULL, line)) {
        return forInError(node, "FOR ... IN is not supported here.");
    }

    AST *prelude = NULL;
    if (isString) {
        char holdName[48];
        snprintf(holdName, sizeof(holdName), "__forin_string_%d", id);
        if (!forInDeclareHidden(decls, holdName, ct, NULL, line)) {
            return forInError(node, "FOR ... IN is not supported here.");
        }
        prelude = createAssignment(createVarRef(holdName, ct, NULL, line), collection, line);
        collection = createVarRef(holdName, ct, NULL, line);
    }
    node->left = NULL;

    AST *first = NULL, *last = NULL;
    if (isString) {
        first = createNumberLiteral(1, TYPE_INTEGER, line);
        last = createCall("length", copyAST(collection), TYPE_INTEGER, line);
    } else {
        first = createCall("low", copyAST(collection), TYPE_INTEGER, line);
        last = createCall("high", copyAST(collection), TYPE_INTEGER, line);
    }

    AST *element = newASTNode(AST_ARRAY_ACCESS, NULL);
    setLeft(element, collection);
    addChild(element, createVarRef(indexName, TYPE_INTEGER, NULL, line));
    AST *array = isString ? NULL : withResolvedType(collection->type_def);

    AST *loopBody = newASTNode(AST_COMPOUND, NULL);
    addChild(loopBody, forInTake(node, loopVar, element, array && array->type == AST_ARRAY_TYPE ? array->right : NULL, line));
    addChild(loopBody, body);

    AST *loop = newASTNode(AST_FOR_TO, NULL);
    setLeft(loop, first);
    setRight(loop, last);
    setExtra(loop, loopBody);
    addChild(loop, createVarRef(indexName, TYPE_INTEGER, NULL, line));

    node->extra = NULL; node->children[0] = NULL; node->child_count = 0;
    freeAST(node);

    if (prelude) {
        AST *both = newASTNode(AST_COMPOUND, NULL);
        addChild(both, prelude);
        addChild(both, loop);
        return both;
    }
    return loop;
}

/* Set when a unit this program uses raises or handles an exception: the
 * program then declares the two exception globals even if its own text has
 * no try or raise. */
static PSCAL_THREAD_LOCAL bool gUnitUsesExceptions = false;

static void ensureExceptionGlobals(AST *root) {
    if (!root || !(astContainsExceptions(root) || gUnitUsesExceptions)) {
        return;
    }

    AST *decls = getDeclsCompound(root);
    if (!decls) {
        return;
    }

    /* A unit that raises was compiled first and already has the globals
     * (pascalLowerUnit); a second declaration here would redefine them. */
    static const struct { const char *name; VarType type; } globals[] = {
        { "__pas_exc_pending", TYPE_BOOLEAN },
        { "__pas_exc_message", TYPE_STRING },
        { "__pas_exc_class", TYPE_STRING },
    };
    for (size_t g = 0; g < sizeof(globals) / sizeof(globals[0]); g++) {
        bool has = gUnitUsesExceptions && lookupGlobalSymbol(globals[g].name) != NULL;
        for (int i = 0; !has && i < decls->child_count; i++) {
            AST *child = decls->children[i];
            if (!child || child->type != AST_VAR_DECL) {
                continue;
            }
            for (int j = 0; j < child->child_count; j++) {
                AST *varNode = child->children[j];
                if (varNode && varNode->token && varNode->token->value &&
                    strcasecmp(varNode->token->value, globals[g].name) == 0) {
                    has = true;
                }
            }
        }
        if (has) {
            continue;
        }
        AST *decl = newASTNode(AST_VAR_DECL, NULL);
        Token *tok = newToken(TOKEN_IDENTIFIER, globals[g].name, 0, 0);
        AST *var = newASTNode(AST_VARIABLE, tok);
        setTypeAST(var, globals[g].type);
        addChild(decl, var);
        setRight(decl, cloneTypeForVar(globals[g].type, NULL, 0));
        setTypeAST(decl, globals[g].type);
        setLeft(decl, globals[g].type == TYPE_BOOLEAN ? createBooleanLiteral(false, 0)
                                                      : createStringLiteral("", TYPE_STRING, 0));
        addChild(decls, decl);
    }
}

static AST *resolveTypeAliasLocal(AST *type_node) {
    if (!type_node) {
        return NULL;
    }

    while (type_node) {
        if ((type_node->type == AST_TYPE_REFERENCE || type_node->type == AST_VARIABLE) &&
            type_node->token && type_node->token->value) {
            AST *resolved = lookupType(type_node->token->value);
            if (!resolved || resolved == type_node) {
                break;
            }
            type_node = resolved;
            continue;
        }

        if (type_node->type == AST_TYPE_DECL && type_node->left) {
            type_node = type_node->left;
            continue;
        }

        break;
    }

    return type_node;
}

static bool astIsInterface(AST *node) {
    AST *resolved = resolveTypeAliasLocal(node);
    return resolved && resolved->type == AST_INTERFACE;
}

static bool astIsRecord(AST *node) {
    AST *resolved = resolveTypeAliasLocal(node);
    return resolved && resolved->type == AST_RECORD_TYPE;
}

static AST *findRecordMethod(AST *recordType, const char *name) {
    AST *resolved = resolveTypeAliasLocal(recordType);
    if (!resolved || resolved->type != AST_RECORD_TYPE || !name) {
        return NULL;
    }

    while (resolved && resolved->type == AST_RECORD_TYPE) {
        for (int i = 0; i < resolved->child_count; i++) {
            AST *child = resolved->children[i];
            if (!child) {
                continue;
            }
            if ((child->type == AST_PROCEDURE_DECL || child->type == AST_FUNCTION_DECL) &&
                child->token && child->token->value &&
                strcasecmp(child->token->value, name) == 0) {
                return child;
            }
        }

        AST *parentType = resolveTypeAliasLocal(resolved->extra);
        if (!parentType || parentType == resolved) {
            break;
        }
        resolved = parentType;
    }

    return NULL;
}

static void markRecordAgainstInterface(AST *recordType, AST *interfaceType);
static void validateEmbeddedRecordBases(void);

static void markRecordAgainstInterfaceList(AST *recordType, AST *baseList) {
    if (!baseList) {
        return;
    }

    if (baseList->type == AST_LIST) {
        for (int i = 0; i < baseList->child_count; i++) {
            markRecordAgainstInterface(recordType, baseList->children[i]);
        }
    } else {
        markRecordAgainstInterface(recordType, baseList);
    }
}

static void markRecordAgainstInterface(AST *recordType, AST *interfaceType) {
    AST *resolvedInterface = resolveTypeAliasLocal(interfaceType);
    if (!resolvedInterface || astNoRoomFor(resolvedInterface) || resolvedInterface->type != AST_INTERFACE) {
        return;
    }

    if (resolvedInterface->extra) {
        markRecordAgainstInterfaceList(recordType, resolvedInterface->extra);
    }

    for (int i = 0; i < resolvedInterface->child_count; i++) {
        AST *method = resolvedInterface->children[i];
        if (!method || (method->type != AST_PROCEDURE_DECL && method->type != AST_FUNCTION_DECL)) {
            continue;
        }
        if (!method->token || !method->token->value) {
            continue;
        }
        AST *recordMethod = findRecordMethod(recordType, method->token->value);
        if (recordMethod) {
            recordMethod->is_virtual = true;
        }
    }
}

static void markVirtualMethodsForInterfaces(void) {
    bool any = false;
    for (TypeEntry *entry = type_table; entry && !any; entry = entry->next) any = astIsInterface(entry->typeAST);
    if (!any) return;
    for (TypeEntry *recordEntry = type_table; recordEntry; recordEntry = recordEntry->next) {
        AST *recordNode = resolveTypeAliasLocal(recordEntry->typeAST);
        if (!astIsRecord(recordNode)) {
            continue;
        }

        for (TypeEntry *ifaceEntry = type_table; ifaceEntry; ifaceEntry = ifaceEntry->next) {
            AST *ifaceNode = ifaceEntry->typeAST;
            if (!astIsInterface(ifaceNode)) {
                continue;
            }
            markRecordAgainstInterface(recordNode, ifaceNode);
        }
    }
}

static void validateEmbeddedRecordBases(void) {
    for (TypeEntry *recordEntry = type_table; recordEntry; recordEntry = recordEntry->next) {
        AST *recordNode = resolveTypeAliasLocal(recordEntry->typeAST);
        if (!astIsRecord(recordNode) || !recordNode->extra) {
            continue;
        }

        AST *baseNode = resolveTypeAliasLocal(recordNode->extra);
        if (!baseNode || baseNode->type != AST_RECORD_TYPE) {
            const char *recordName = (recordEntry->name && *recordEntry->name) ? recordEntry->name : "<anonymous>";
            fprintf(stderr, "Type error: record '%s' inherit target must resolve to a record type.\n", pscalPlainName(recordName));
            pascal_semantic_error_count++;
        }
    }
}

typedef struct {
    AST *declaration;
    bool is_by_ref;
} CaptureInfo;

typedef struct {
    CaptureInfo *items;
    size_t count;
    size_t capacity;
} CaptureCollection;

#define MAX_CLOSURE_CAPTURES (sizeof(((Symbol *)0)->upvalues) / sizeof(((Symbol *)0)->upvalues[0]))

static void captureCollectionInit(CaptureCollection *collection) {
    if (!collection) {
        return;
    }
    collection->items = NULL;
    collection->count = 0;
    collection->capacity = 0;
}

static void captureCollectionFree(CaptureCollection *collection) {
    if (!collection) {
        return;
    }
    free(collection->items);
    collection->items = NULL;
    collection->count = 0;
    collection->capacity = 0;
}

static bool captureCollectionAdd(CaptureCollection *collection, AST *decl, bool is_by_ref) {
    if (!collection || !decl) {
        return false;
    }

    for (size_t i = 0; i < collection->count; i++) {
        if (collection->items[i].declaration == decl) {
            if (is_by_ref) {
                collection->items[i].is_by_ref = true;
            }
            return true;
        }
    }

    if (collection->count >= MAX_CLOSURE_CAPTURES) {
        return false;
    }

    if (collection->count == collection->capacity) {
        size_t new_capacity = collection->capacity ? collection->capacity * 2 : 8;
        if (new_capacity > MAX_CLOSURE_CAPTURES) {
            new_capacity = MAX_CLOSURE_CAPTURES;
        }
        CaptureInfo *resized = (CaptureInfo *)realloc(collection->items, new_capacity * sizeof(CaptureInfo));
        if (!resized) {
            return false;
        }
        collection->items = resized;
        collection->capacity = new_capacity;
    }

    collection->items[collection->count].declaration = decl;
    collection->items[collection->count].is_by_ref = is_by_ref;
    collection->count++;
    return true;
}

static void ensureRegistry(void) {
    if (!gRegistryInitialized) {
        closureRegistryInit(&gClosureRegistry);
        gRegistryInitialized = true;
    }
    closureRegistryReset(&gClosureRegistry);
}

static AST *findEnclosingFunction(AST *node) {
    if (!node) {
        return NULL;
    }
    AST *curr = node->parent;
    while (curr) {
        if (curr->type == AST_FUNCTION_DECL || curr->type == AST_PROCEDURE_DECL) {
            return curr;
        }
        curr = curr->parent;
    }
    return NULL;
}

static AST *getRoutineBody(AST *routine) {
    if (!routine) {
        return NULL;
    }
    if (routine->type == AST_FUNCTION_DECL) {
        return routine->extra;
    }
    if (routine->type == AST_PROCEDURE_DECL) {
        return routine->right;
    }
    return NULL;
}

static void collectCapturesVisitor(AST *node, AST *func, CaptureCollection *captures) {
    if (!node || astNoRoomFor(node) || !func || !captures) {
        return;
    }
    if (node->type == AST_FUNCTION_DECL || node->type == AST_PROCEDURE_DECL) {
        return;
    }

    if (node->type == AST_VARIABLE && node->token && node->token->value) {
        const char *name = node->token->value;
        AST *decl = findStaticDeclarationInAST(name, node, gProgramRoot);
        if (decl && decl->type == AST_VAR_DECL) {
            AST *owner = findEnclosingFunction(decl);
            if (owner && owner != func) {
                bool is_by_ref = decl->by_ref != 0;
                captureCollectionAdd(captures, decl, is_by_ref);
            }
        }
    }

    if (node->left) {
        collectCapturesVisitor(node->left, func, captures);
    }
    if (node->right) {
        collectCapturesVisitor(node->right, func, captures);
    }
    if (node->extra) {
        collectCapturesVisitor(node->extra, func, captures);
    }
    for (int i = 0; i < node->child_count; i++) {
        collectCapturesVisitor(node->children[i], func, captures);
    }
}

static bool collectFunctionCaptureDescriptors(AST *func,
                                              ClosureCaptureDescriptor **out_descriptors,
                                              size_t *out_count) {
    if (out_descriptors) {
        *out_descriptors = NULL;
    }
    if (out_count) {
        *out_count = 0;
    }
    if (!func) {
        return false;
    }

    AST *body = getRoutineBody(func);
    if (!body) {
        return true;
    }

    CaptureCollection captures;
    captureCollectionInit(&captures);
    collectCapturesVisitor(body, func, &captures);

    if (captures.count == 0) {
        captureCollectionFree(&captures);
        return true;
    }

    size_t count = captures.count;
    ClosureCaptureDescriptor *descriptors = (ClosureCaptureDescriptor *)calloc(count, sizeof(ClosureCaptureDescriptor));
    if (!descriptors) {
        captureCollectionFree(&captures);
        return false;
    }

    for (size_t i = 0; i < count; i++) {
        descriptors[i].slot_index = (uint8_t)i;
        descriptors[i].is_by_ref = captures.items[i].is_by_ref;
    }

    captureCollectionFree(&captures);

    if (out_descriptors) {
        *out_descriptors = descriptors;
    } else {
        free(descriptors);
    }
    if (out_count) {
        *out_count = count;
    }
    return true;
}

static void applyCaptureLayoutToSymbol(Symbol *sym,
                                       const ClosureCaptureDescriptor *descriptors,
                                       size_t descriptor_count) {
    if (!sym) {
        return;
    }
    size_t limit = descriptor_count;
    if (limit > MAX_CLOSURE_CAPTURES) {
        limit = MAX_CLOSURE_CAPTURES;
    }
    sym->upvalue_count = (uint8_t)limit;
    for (size_t i = 0; i < limit; i++) {
        uint8_t slot = descriptors ? descriptors[i].slot_index : (uint8_t)i;
        sym->upvalues[i].index = slot;
        sym->upvalues[i].isLocal = false;
        sym->upvalues[i].is_ref = descriptors ? descriptors[i].is_by_ref : false;
    }
    sym->closure_captures = limit > 0;
}

static Symbol *symbolForRoutine(AST *routine) {
    if (!routine || !routine->token || !routine->token->value) {
        return NULL;
    }
    char lowered[MAX_SYMBOL_LENGTH];
    strncpy(lowered, routine->token->value, MAX_SYMBOL_LENGTH - 1);
    lowered[MAX_SYMBOL_LENGTH - 1] = '\0';
    toLowerString(lowered);
    Symbol *sym = lookupProcedure(lowered);
    if (!sym) {
        sym = lookupGlobalSymbol(lowered);
    }
    return sym;
}

static void analyzeClosureCaptures(AST *node) {
    if (!node || astNoRoomFor(node)) {
        return;
    }
    if (node->type == AST_FUNCTION_DECL || node->type == AST_PROCEDURE_DECL) {
        ClosureCaptureDescriptor *descriptors = NULL;
        size_t descriptor_count = 0;
        collectFunctionCaptureDescriptors(node, &descriptors, &descriptor_count);
        bool captures = descriptor_count > 0;
        closureRegistryRecord(&gClosureRegistry, node, captures, descriptors, descriptor_count, false);
        Symbol *sym = symbolForRoutine(node);
        if (sym) {
            if (captures) {
                applyCaptureLayoutToSymbol(sym, descriptors, descriptor_count);
            } else {
                sym->closure_captures = false;
                sym->upvalue_count = 0;
            }
            sym->closure_escapes = false;
        }
        free(descriptors);
    }
    if (node->left) {
        analyzeClosureCaptures(node->left);
    }
    if (node->right) {
        analyzeClosureCaptures(node->right);
    }
    if (node->extra) {
        analyzeClosureCaptures(node->extra);
    }
    for (int i = 0; i < node->child_count; i++) {
        analyzeClosureCaptures(node->children[i]);
    }
}

static void noteClosureEscape(AST *decl) {
    if (!decl) {
        return;
    }
    bool captures = closureRegistryCaptures(&gClosureRegistry, decl);
    closureRegistryRecord(&gClosureRegistry, decl, captures, NULL, 0, true);
    Symbol *sym = symbolForRoutine(decl);
    if (!sym) {
        return;
    }
    sym->closure_escapes = true;
    if (captures && sym->upvalue_count == 0) {
        size_t descriptor_count = 0;
        const ClosureCaptureDescriptor *descriptors =
            closureRegistryGetDescriptors(&gClosureRegistry, decl, &descriptor_count);
        if (descriptors && descriptor_count > 0) {
            applyCaptureLayoutToSymbol(sym, descriptors, descriptor_count);
        }
    }
}

static void checkClosureEscapes(AST *node) {
    if (!node || astNoRoomFor(node)) {
        return;
    }

    if (node->type == AST_VARIABLE && node->token && node->token->value) {
        const char *name = node->token->value;
        AST *decl = findStaticDeclarationInAST(name, node, gProgramRoot);
        if (decl && (decl->type == AST_FUNCTION_DECL || decl->type == AST_PROCEDURE_DECL)) {
            if (closureRegistryCaptures(&gClosureRegistry, decl)) {
                AST *parent = node->parent;
                bool partOfCall = false;
                bool assigningFunctionResult = false;
                if (parent && parent->type == AST_PROCEDURE_CALL && parent->token && parent->token->value &&
                    node->token && node->token->value &&
                    strcasecmp(parent->token->value, node->token->value) == 0) {
                    partOfCall = true;
                }
                if (!partOfCall && parent && parent->type == AST_ASSIGN && parent->left == node) {
                    AST *enclosing = findEnclosingFunction(node);
                    if (enclosing == decl) {
                        assigningFunctionResult = true;
                    }
                }
                if (!partOfCall && !assigningFunctionResult) {
                    noteClosureEscape(decl);
                }
            }
        }
    }

    if (node->left) {
        checkClosureEscapes(node->left);
    }
    if (node->right) {
        checkClosureEscapes(node->right);
    }
    if (node->extra) {
        checkClosureEscapes(node->extra);
    }
    for (int i = 0; i < node->child_count; i++) {
        checkClosureEscapes(node->children[i]);
    }
}

/* A unit is compiled as soon as it is parsed, before the program's own
 * analysis, so its try, raise, with and for-in statements are lowered here.
 * They used to reach the compiler as they were: a raise in a unit was
 * reported as an unhandled node and did nothing. The caller annotates the
 * unit again afterwards. */
/* ---- Untyped parameters ----
 * `procedure P(var x)` (also const, out): x refers to the caller's variable,
 * whatever its type, as in Free Pascal. The parser declares x a Pointer
 * passed by value (AST.untyped_param). Here each call passes @arg (an
 * untyped parameter passed on is already that pointer), and in the body
 *   T(x)        is the variable viewed as T: T's pointer dereferenced
 *               (a typecast pointer reads the variable when it is a T, and
 *               a scalar T over a string's or byte array's bytes, as PT(p)^
 *               does);
 *   @x, Addr(x) is that pointer;
 *   x           as Move's, FillChar's, BlockRead's or BlockWrite's buffer is
 *               the variable (x^).
 * Any other use of x is an error, as in Free Pascal, and so is writing
 * through a const one, or passing something other than a variable. */
typedef struct {
    const char *names[64];
    bool is_const[64];
    int count;
} PasUntypedScope;

static int pasUntypedIndex(const PasUntypedScope *sc, AST *n) {
    if (!sc || !n || n->type != AST_VARIABLE || !n->token || !n->token->value || n->child_count) return -1;
    for (int i = sc->count - 1; i >= 0; i--) {
        if (strcasecmp(sc->names[i], n->token->value) == 0) return i;
    }
    return -1;
}

static void pasUntypedError(AST *at, const char *fmt, const char *name) {
    fprintf(stderr, "%s: Type error: ", pscalLineName(nodeLine(at)));
    fprintf(stderr, fmt, name ? name : "");
    fprintf(stderr, "\n");
    pascal_semantic_error_count++;
}

static bool pasNameIsType(const char *name) {
    if (!name || !*name) return false;
    if (lookupProcedure(name)) return false;
    if (lookupType(name)) return true;
    VarType vt = lookupBuiltinPascalTypeName(name);
    return vt != TYPE_UNKNOWN && vt != TYPE_VOID;
}

/* T(x) for untyped x: (^T)(x)^, through a pointer type registered once per
 * T as __pas_untyped_ptr_t. */
static AST *pasUntypedCast(AST *call, AST *x) {
    const char *tname = call->token->value;
    char ptrName[300];
    snprintf(ptrName, sizeof(ptrName), "__pas_untyped_ptr_%s", tname);
    for (char *c = ptrName; *c; c++) *c = (char)tolower((unsigned char)*c);
    if (!lookupType(ptrName)) {
        int line = nodeLine(call);
        Token *baseTok = newToken(TOKEN_IDENTIFIER, tname, line, 0);
        AST *base = newASTNode(AST_VARIABLE, baseTok);
        freeToken(baseTok);
        AST *known = lookupType(tname);
        VarType bt = known ? known->var_type : lookupBuiltinPascalTypeName(tname);
        setTypeAST(base, bt);
        AST *ptr = newASTNode(AST_POINTER_TYPE, NULL);
        setRight(ptr, base);
        setTypeAST(ptr, TYPE_POINTER);
        insertType(ptrName, ptr);
        freeAST(ptr);
    }
    free(call->token->value);
    call->token->value = strdup(ptrName);
    call->token->length = strlen(ptrName);
    setTypeAST(call, TYPE_POINTER);
    call->type_def = lookupType(ptrName);
    (void)x;
    Token *caret = newToken(TOKEN_CARET, "^", nodeLine(call), 0);
    AST *deref = newASTNode(AST_DEREFERENCE, caret);
    freeToken(caret);
    setLeft(deref, call);
    return deref;
}

/* The untyped parameter at the root of T(x).f[i]..., or -1. */
static int pasUntypedCastRoot(const PasUntypedScope *sc, AST *n) {
    while (n && (n->type == AST_FIELD_ACCESS || n->type == AST_ARRAY_ACCESS || n->type == AST_DEREFERENCE)) {
        n = n->left;
    }
    if (n && n->type == AST_PROCEDURE_CALL && !n->left && n->child_count == 1 && n->token &&
        pasNameIsType(n->token->value)) {
        return pasUntypedIndex(sc, n->children[0]);
    }
    return -1;
}

static bool pasUntypedArgIsVariable(AST *a) {
    if (!a) return false;
    switch (a->type) {
        case AST_VARIABLE:
        case AST_FIELD_ACCESS:
        case AST_ARRAY_ACCESS:
        case AST_DEREFERENCE:
            return true;
        case AST_PROCEDURE_CALL:   /* a typecast of a variable */
            return !a->left && a->child_count == 1 && a->token && pasNameIsType(a->token->value) &&
                   pasUntypedArgIsVariable(a->children[0]);
        default:
            return false;
    }
}

static void pasLowerUntypedAt(AST **slot, PasUntypedScope *sc);
static PSCAL_THREAD_LOCAL const char *gPasUntypedUnit = NULL;  /* the unit being lowered */

/* The declared type of variable `name` as seen at node `at`: a routine's
 * parameter or local, else the program's. */
static AST *pasDeclaredVarType(const char *name, AST *at) {
    for (AST *p = at; p; p = p->parent) {
        AST *decls = NULL;
        if (p->type == AST_FUNCTION_DECL || p->type == AST_PROCEDURE_DECL) {
            for (int i = 0; i < p->child_count; i++) {
                AST *g = p->children[i];
                if (!g || g->type != AST_VAR_DECL) continue;
                for (int j = 0; j < g->child_count; j++) {
                    AST *v = g->children[j];
                    if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return g->right;
                }
            }
            AST *block = (p->type == AST_FUNCTION_DECL) ? p->extra : p->right;
            decls = (block && block->type == AST_BLOCK && block->child_count > 0) ? block->children[0] : NULL;
        } else if (p->type == AST_PROGRAM || p->type == AST_UNIT) {
            decls = getDeclsCompound(p);
        } else {
            continue;
        }
        for (int i = 0; decls && i < decls->child_count; i++) {
            AST *g = decls->children[i];
            if (!g || g->type != AST_VAR_DECL) continue;
            for (int j = 0; j < g->child_count; j++) {
                AST *v = g->children[j];
                if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return g->right;
            }
        }
    }
    return NULL;
}

/* The parameters (VAR_DECL children) a call's arguments meet: a declared
 * routine's, or those of the routine type of the variable called through. */
static AST *pasCallParams(AST *call) {
    Symbol *callee = NULL;
    if (call->token && call->token->value) {
        if (call->left) {
            if (call->left->type == AST_VARIABLE && call->left->token && call->left->token->value) {
                char q[512];
                snprintf(q, sizeof(q), "%s.%s", call->left->token->value, call->token->value);
                callee = lookupProcedure(q);
            }
        } else {
            callee = lookupProcedure(call->token->value);
            if (!callee && gPasUntypedUnit) {
                /* inside a unit its own routines are entered as unit.name */
                char q[512];
                snprintf(q, sizeof(q), "%s.%s", gPasUntypedUnit, call->token->value);
                callee = lookupProcedure(q);
            }
        }
    }
    if (callee && callee->is_alias && callee->real_symbol) callee = callee->real_symbol;
    if (callee && callee->type_def &&
        (callee->type_def->type == AST_PROCEDURE_DECL || callee->type_def->type == AST_FUNCTION_DECL)) {
        return callee->type_def;
    }
    if (call->left || !call->token || !call->token->value) return NULL;
    AST *t = pasDeclaredVarType(call->token->value, call);
    for (int hops = 0; t && hops < 8 && t->type != AST_PROC_PTR_TYPE; hops++) {
        AST *next = NULL;
        if (t->type == AST_TYPE_REFERENCE && t->right) next = t->right;
        else if (t->type == AST_VARIABLE && t->token && t->token->value) next = lookupType(t->token->value);
        if (next == t) break;
        t = next;
    }
    if (t && t->type == AST_PROC_PTR_TYPE && t->child_count > 0 && t->children[0]) return t->children[0];
    return NULL;
}

/* Whether routine r itself (not one it is nested in) declares name, as a
 * parameter, variable or constant. */
static bool pasRoutineOwnsName(AST *r, const char *name) {
    for (int i = 0; i < r->child_count; i++) {
        AST *g = r->children[i];
        if (!g || g->type != AST_VAR_DECL) continue;
        for (int j = 0; j < g->child_count; j++) {
            AST *v = g->children[j];
            if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return true;
        }
    }
    AST *block = (r->type == AST_FUNCTION_DECL) ? r->extra : r->right;
    AST *decls = (block && block->type == AST_BLOCK && block->child_count > 0) ? block->children[0] : NULL;
    for (int i = 0; decls && i < decls->child_count; i++) {
        AST *g = decls->children[i];
        if (!g) continue;
        if (g->type == AST_CONST_DECL) {
            if (g->token && g->token->value && strcasecmp(g->token->value, name) == 0) return true;
            continue;
        }
        if (g->type != AST_VAR_DECL) continue;
        for (int j = 0; j < g->child_count; j++) {
            AST *v = g->children[j];
            if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return true;
        }
    }
    return false;
}

static void pasLowerUntypedKids(AST *n, PasUntypedScope *sc, bool skipChildren) {
    if (n->left) pasLowerUntypedAt(&n->left, sc);
    if (n->right && n->type != AST_FIELD_ACCESS) pasLowerUntypedAt(&n->right, sc);
    if (n->extra) pasLowerUntypedAt(&n->extra, sc);
    if (skipChildren) return;
    for (int i = 0; i < n->child_count; i++) {
        if (n->children[i]) pasLowerUntypedAt(&n->children[i], sc);
    }
}

static void pasLowerUntypedAt(AST **slot, PasUntypedScope *sc) {
    AST *n = *slot;
    if (!n || astNoRoomFor(n)) return;
    if (n->type == AST_PROCEDURE_DECL || n->type == AST_FUNCTION_DECL) {
        PasUntypedScope inner = *sc;
        /* the routine's own names hide the enclosing routine's */
        int kept = 0;
        for (int i = 0; i < inner.count; i++) {
            if (!pasRoutineOwnsName(n, inner.names[i])) {
                inner.names[kept] = inner.names[i];
                inner.is_const[kept] = inner.is_const[i];
                kept++;
            }
        }
        inner.count = kept;
        for (int i = 0; i < n->child_count; i++) {
            AST *g = n->children[i];
            if (!g || g->type != AST_VAR_DECL || !g->untyped_param) continue;
            for (int j = 0; j < g->child_count && inner.count < 64; j++) {
                AST *v = g->children[j];
                if (!v || !v->token || !v->token->value) continue;
                inner.names[inner.count] = v->token->value;
                inner.is_const[inner.count] = g->is_const_param;
                inner.count++;
            }
        }
        /* the parameters are declarations, not uses */
        pasLowerUntypedKids(n, &inner, true);
        return;
    }
    if (sc->count == 0) {
        /* nothing to rewrite here, but calls still pass @arg */
        if (n->type != AST_PROCEDURE_CALL) {
            pasLowerUntypedKids(n, sc, false);
            return;
        }
    }
    if (n->type == AST_ADDR_OF && pasUntypedIndex(sc, n->left) >= 0) {
        AST *x = n->left;
        n->left = NULL;
        x->parent = n->parent;
        freeAST(n);
        *slot = x;
        return;
    }
    if (n->type == AST_ASSIGN) {
        int root = pasUntypedCastRoot(sc, n->left);
        if (root >= 0 && sc->is_const[root]) {
            pasUntypedError(n, "'%s' is a const parameter: it cannot be assigned to.", sc->names[root]);
        }
    }
    if (n->type == AST_PROCEDURE_CALL && n->token && n->token->value) {
        const char *name = n->token->value;
        /* T(x) */
        if (!n->left && n->child_count == 1 && pasUntypedIndex(sc, n->children[0]) >= 0 && pasNameIsType(name)) {
            AST *parent = n->parent;
            AST *deref = pasUntypedCast(n, n->children[0]);
            deref->parent = parent;
            *slot = deref;
            return;
        }
        AST *decl = pasCallParams(n);
        bool handled[64] = {false};
        if (decl) {
            for (int i = 0; i < n->child_count && i < decl->child_count && i < 64; i++) {
                AST *param = decl->children[i];
                AST *arg = n->children[i];
                if (!param || param->type != AST_VAR_DECL || !param->untyped_param || !arg) continue;
                int ui = pasUntypedIndex(sc, arg);
                if (ui >= 0) {
                    /* passed on: already the pointer */
                    if (sc->is_const[ui] && !param->is_const_param) {
                        pasUntypedError(arg, "'%s' is a const parameter: it cannot be passed as a var parameter.",
                                        sc->names[ui]);
                    }
                    handled[i] = true;
                    continue;
                }
                if (!pasUntypedArgIsVariable(arg)) {
                    pasUntypedError(arg, "an untyped parameter of '%s' takes a variable.", name);
                    handled[i] = true;
                    continue;
                }
                Token *at = newToken(TOKEN_AT, "@", nodeLine(arg), 0);
                AST *addr = newASTNode(AST_ADDR_OF, at);
                freeToken(at);
                setLeft(addr, arg);
                addr->parent = n;
                n->children[i] = addr;
            }
        } else if (!n->left) {
            /* Move(src, dst, n), FillChar(x, n, v), BlockRead/BlockWrite(f,
             * buf, n): the variable itself */
            int bufs[2] = {-1, -1};
            int written = -1;
            bool gives = false;
            int sides = pascalByteRoutineSides(name, &gives);
            if (sides > 0) { bufs[0] = 0; if (sides > 1) bufs[1] = 1; written = gives ? -1 : sides - 1; }
            else if (strcasecmp(name, "blockread") == 0) { bufs[0] = 1; written = 1; }
            else if (strcasecmp(name, "blockwrite") == 0) { bufs[0] = 1; }
            for (int b = 0; b < 2; b++) {
                int i = bufs[b];
                if (i < 0 || i >= n->child_count || i >= 64) continue;
                int ui = pasUntypedIndex(sc, n->children[i]);
                if (ui < 0) continue;
                if (i == written && sc->is_const[ui]) {
                    pasUntypedError(n, "'%s' is a const parameter: it cannot be written to.", sc->names[ui]);
                }
                AST *x = n->children[i];
                Token *caret = newToken(TOKEN_CARET, "^", nodeLine(x), 0);
                AST *deref = newASTNode(AST_DEREFERENCE, caret);
                freeToken(caret);
                setLeft(deref, x);
                deref->parent = n;
                n->children[i] = deref;
                handled[i] = true;
            }
        }
        if (n->left) pasLowerUntypedAt(&n->left, sc);
        for (int i = 0; i < n->child_count; i++) {
            if (i < 64 && handled[i]) continue;
            if (n->children[i]) pasLowerUntypedAt(&n->children[i], sc);
        }
        return;
    }
    int ui = pasUntypedIndex(sc, n);
    if (ui >= 0) {
        const char *x = sc->names[ui];
        fprintf(stderr,
                "%s: Type error: '%s' is an untyped parameter: use it through a typecast such as "
                "LongInt(%s) or TMyRecord(%s), take @%s, or pass it to Move, FillChar, BlockRead, "
                "BlockWrite or another untyped parameter.\n",
                pscalLineName(nodeLine(n)), pscalPlainName(x), pscalPlainName(x), pscalPlainName(x), pscalPlainName(x));
        pascal_semantic_error_count++;
        return;
    }
    pasLowerUntypedKids(n, sc, false);
}

/* ---- absolute ----
 * `v: T absolute other`: v is other's storage seen as T, as in Free Pascal.
 * PSCAL keeps values as values, so
 *   other of the same type     v is another name for other;
 *   other an untyped parameter v is T(other), the caller's variable as T
 *                              (lowered with the untyped parameters);
 *   other of another type      a compile error;
 *   other's type not known     v is other viewed through a T pointer
 *                              (checked as a pointer cast is, when run).
 * v's own declaration is dropped: it has no storage. */
typedef struct {
    const char *names[64];
    AST *repl[64];        /* what a use of v becomes (copied per use) */
    AST *wtarget[64];     /* an ordinal over another: what a write stores to */
    const char *wcast[64];/* ... through this value cast */
    int count;
} PasAbsScope;

static int pasAbsIndex(const PasAbsScope *sc, AST *n) {
    if (!n || n->type != AST_VARIABLE || !n->token || !n->token->value || n->child_count) return -1;
    for (int i = sc->count - 1; i >= 0; i--) {
        if (strcasecmp(sc->names[i], n->token->value) == 0) return i;
    }
    return -1;
}

/* The VAR_DECL that declares `name` as seen from `at`, with whether it is a
 * routine's parameter. */
static AST *pasFindVarDecl(const char *name, AST *at, bool *isParam) {
    *isParam = false;
    for (AST *p = at; p; p = p->parent) {
        AST *decls = NULL;
        if (p->type == AST_FUNCTION_DECL || p->type == AST_PROCEDURE_DECL) {
            for (int i = 0; i < p->child_count; i++) {
                AST *g = p->children[i];
                if (!g || g->type != AST_VAR_DECL) continue;
                for (int j = 0; j < g->child_count; j++) {
                    AST *v = g->children[j];
                    if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) {
                        *isParam = true;
                        return g;
                    }
                }
            }
            AST *block = (p->type == AST_FUNCTION_DECL) ? p->extra : p->right;
            decls = (block && block->type == AST_BLOCK && block->child_count > 0) ? block->children[0] : NULL;
        } else if (p->type == AST_BLOCK && p->parent &&
                   p->parent->type != AST_FUNCTION_DECL && p->parent->type != AST_PROCEDURE_DECL) {
            decls = p->child_count > 0 ? p->children[0] : NULL;
        } else if (p->type == AST_UNIT) {
            /* a unit's interface (left) and implementation (extra) */
            for (int side = 0; side < 2; side++) {
                AST *d = side == 0 ? p->left : p->extra;
                for (int i = 0; d && i < d->child_count; i++) {
                    AST *g = d->children[i];
                    if (!g || g->type != AST_VAR_DECL) continue;
                    for (int j = 0; j < g->child_count; j++) {
                        AST *v = g->children[j];
                        if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return g;
                    }
                }
            }
            continue;
        } else {
            continue;
        }
        for (int i = 0; decls && i < decls->child_count; i++) {
            AST *g = decls->children[i];
            if (!g || g->type != AST_VAR_DECL) continue;
            for (int j = 0; j < g->child_count; j++) {
                AST *v = g->children[j];
                if (v && v->token && v->token->value && strcasecmp(v->token->value, name) == 0) return g;
            }
        }
    }
    return NULL;
}

/* A type node's name for comparing: its own, or the builtin it spells. */
static const char *pasTypeNodeName(AST *t) {
    if (!t) return NULL;
    if ((t->type == AST_VARIABLE || t->type == AST_TYPE_REFERENCE) && t->token && t->token->value) {
        if (t->type == AST_VARIABLE && t->right) return NULL;   /* string[n] */
        return t->token->value;
    }
    return NULL;
}

/* 1 the same type, 0 different, -1 cannot tell. */
static int pasSameDeclaredType(AST *a, AST *b) {
    const char *na = pasTypeNodeName(a), *nb = pasTypeNodeName(b);
    if (!na || !nb) {
        bool sa = a && a->type == AST_VARIABLE && a->var_type == TYPE_STRING;
        bool sb = b && b->type == AST_VARIABLE && b->var_type == TYPE_STRING;
        if (sa && sb) return 1;    /* string and string[n]: both strings */
        if ((na && !nb) || (!na && nb)) return 0;   /* a name against an anonymous type */
        /* two anonymous types: a set, array, record or pointer against
         * another kind is another type */
        if (a && b && a->var_type != b->var_type && a->var_type != TYPE_UNKNOWN && b->var_type != TYPE_UNKNOWN) {
            return 0;
        }
        return -1;
    }
    if (strcasecmp(na, nb) == 0) return 1;
    AST *ta = lookupType(na), *tb = lookupType(nb);
    if (ta && tb) return ta == tb ? 1 : 0;
    if (ta || tb) return 0;
    VarType va = lookupBuiltinPascalTypeName(na), vb = lookupBuiltinPascalTypeName(nb);
    if (va == TYPE_UNKNOWN || va == TYPE_VOID || vb == TYPE_UNKNOWN || vb == TYPE_VOID) return -1;
    return va == vb ? 1 : 0;
}

static AST *pasMakeVarRef(const char *name, int line) {
    Token *t = newToken(TOKEN_IDENTIFIER, name, line, 0);
    AST *v = newASTNode(AST_VARIABLE, t);
    freeToken(t);
    return v;
}

/* An ordinal type's size in bytes, by name; 0 for anything else. */
static int pasOrdinalNameSize(const char *n) {
    static const struct { const char *name; int size; } k[] = {
        {"byte", 1}, {"shortint", 1}, {"char", 1}, {"ansichar", 1}, {"boolean", 1}, {"bytebool", 1},
        {"uint8", 1}, {"int8", 1}, {"word", 2}, {"smallint", 2}, {"uint16", 2}, {"int16", 2},
        {"wordbool", 2}, {"longint", 4}, {"longword", 4}, {"cardinal", 4}, {"dword", 4},
        {"uint32", 4}, {"int32", 4}, {"longbool", 4}, {"int64", 8}, {"qword", 8}, {"uint64", 8},
    };
    if (!n) return 0;
    for (size_t i = 0; i < sizeof(k) / sizeof(k[0]); i++) {
        if (strcasecmp(n, k[i].name) == 0) return k[i].size;
    }
    return 0;
}

static AST *pasMakeCast(const char *typeName, AST *arg, int line) {
    Token *ct = newToken(TOKEN_IDENTIFIER, typeName, line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, ct);
    freeToken(ct);
    addChild(call, arg);
    return call;
}

/* The replacement for uses of absolute variable `decl`, or NULL after
 * reporting why it is refused. An ordinal over another ordinal of the same
 * size (Byte over Char, Word over SmallInt, Byte over a string's length
 * s[0]) is the same bits read as the other type: *wtarget and *wcast are
 * then where a write goes and the cast it goes through. */
static AST *pasAbsoluteReplacement(AST *decl, AST **wtarget, const char **wcast) {
    *wtarget = NULL;
    *wcast = NULL;
    AST *target = decl->extra;
    AST *nameNode = decl->child_count > 0 ? decl->children[0] : NULL;
    const char *vname = (nameNode && nameNode->token) ? nameNode->token->value : "?";
    const char *tname = (target && target->token) ? target->token->value : NULL;
    int line = nodeLine(decl);
    if (!tname) return NULL;
    bool isParam = false;
    AST *tdecl = pasFindVarDecl(tname, decl, &isParam);
    if (tdecl && tdecl->is_absolute) {
        fprintf(stderr, "%s: Type error: '%s' is absolute over '%s', which is itself absolute; name the variable it "
                        "is absolute over.\n", pscalLineName(line), pscalPlainName(vname), pscalPlainName(tname));
        pascal_semantic_error_count++;
        return NULL;
    }
    /* the type to view the target as: its own name, or one registered for
     * an anonymous type */
    const char *castName = pasTypeNodeName(decl->right);
    char anon[300];
    if (!castName) {
        snprintf(anon, sizeof(anon), "__pas_absolute_%s_%d", vname, line);
        for (char *c = anon; *c; c++) *c = (char)tolower((unsigned char)*c);
        if (!lookupType(anon)) insertType(anon, decl->right);
        castName = anon;
    }
    if (tdecl && tdecl->untyped_param) {
        /* T(x): lowered with the untyped parameters */
        Token *ct = newToken(TOKEN_IDENTIFIER, castName, line, 0);
        AST *call = newASTNode(AST_PROCEDURE_CALL, ct);
        freeToken(ct);
        addChild(call, pasMakeVarRef(tname, line));
        return call;
    }
    if (tdecl) {
        int same = pasSameDeclaredType(decl->right, tdecl->right);
        if (same == 1) return pasMakeVarRef(tname, line);
        const char *vt = pasTypeNodeName(decl->right);
        const char *tt = pasTypeNodeName(tdecl->right);
        bool targetString = tdecl->right && tdecl->right->type == AST_VARIABLE &&
                            tdecl->right->var_type == TYPE_STRING;
        int vsize = (vt && !lookupType(vt)) ? pasOrdinalNameSize(vt) : 0;
        int tsize = targetString ? 1 : ((tt && !lookupType(tt)) ? pasOrdinalNameSize(tt) : 0);
        if (same == 0 && vsize > 0 && vsize == tsize) {
            AST *where = pasMakeVarRef(tname, line);
            if (targetString) {
                /* the length byte: s[0] */
                AST *idx = newASTNode(AST_ARRAY_ACCESS, NULL);
                setLeft(idx, where);
                addChild(idx, createNumberLiteral(0, TYPE_INTEGER, line));
                where = idx;
                tt = "char";
            }
            *wtarget = where;
            *wcast = tt;
            return pasMakeCast(vt, copyAST(where), line);
        }
        if (same == 0) {
            fprintf(stderr, "%s: Type error: '%s' is absolute over '%s', a variable of another type: PSCAL keeps "
                            "values as values, so a variable can share storage only with one of the same type, "
                            "an ordinal of the same size, or an untyped parameter.\n", pscalLineName(line), pscalPlainName(vname), pscalPlainName(tname));
            pascal_semantic_error_count++;
            return NULL;
        }
    }
    /* T(@target)^: a typed view of the target, checked when run */
    Token *ct = newToken(TOKEN_IDENTIFIER, castName, line, 0);
    AST *call = newASTNode(AST_PROCEDURE_CALL, ct);
    freeToken(ct);
    Token *at = newToken(TOKEN_AT, "@", line, 0);
    AST *addr = newASTNode(AST_ADDR_OF, at);
    freeToken(at);
    setLeft(addr, pasMakeVarRef(tname, line));
    addChild(call, addr);
    return pasUntypedCast(call, NULL);
}

/* Takes the absolute declarations out of a declaration list into sc. */
static void pasAbsoluteCollect(AST *decls, PasAbsScope *sc) {
    if (!decls) return;
    int kept = 0;
    for (int i = 0; i < decls->child_count; i++) {
        AST *g = decls->children[i];
        if (g && g->type == AST_VAR_DECL && g->is_absolute) {
            AST *nameNode = g->child_count > 0 ? g->children[0] : NULL;
            AST *wtarget = NULL;
            const char *wcast = NULL;
            AST *repl = pasAbsoluteReplacement(g, &wtarget, &wcast);
            if (repl && nameNode && nameNode->token && nameNode->token->value && sc->count < 64) {
                sc->names[sc->count] = strdup(nameNode->token->value);
                sc->repl[sc->count] = repl;
                sc->wtarget[sc->count] = wtarget;
                sc->wcast[sc->count] = wcast ? strdup(wcast) : NULL;
                sc->count++;
                /* Not freed: the parser pointed the expressions it typed at
                 * this declaration's type node (type_def), and the compiler
                 * still reads them. Taken out of the list, it is orphaned,
                 * as the type table orphans a superseded type. */
                g->parent = NULL;
                continue;
            }
            if (repl) freeAST(repl);
            if (wtarget) freeAST(wtarget);
        }
        decls->children[kept++] = g;
    }
    decls->child_count = kept;
    astListChanged(decls);
}

static void pasAbsoluteFree(PasAbsScope *sc, int from) {
    for (int i = from; i < sc->count; i++) {
        free((char *)sc->names[i]);
        freeAST(sc->repl[i]);
        if (sc->wtarget[i]) freeAST(sc->wtarget[i]);
        free((char *)sc->wcast[i]);
    }
    if (sc->count > from) sc->count = from;
}

static void pasLowerAbsoluteAt(AST **slot, PasAbsScope *sc);

static void pasLowerAbsoluteKids(AST *n, PasAbsScope *sc) {
    if (n->left) pasLowerAbsoluteAt(&n->left, sc);
    if (n->right && n->type != AST_FIELD_ACCESS) pasLowerAbsoluteAt(&n->right, sc);
    if (n->extra) pasLowerAbsoluteAt(&n->extra, sc);
    for (int i = 0; i < n->child_count; i++) {
        if (n->children[i]) pasLowerAbsoluteAt(&n->children[i], sc);
    }
}

static void pasLowerAbsoluteAt(AST **slot, PasAbsScope *sc) {
    AST *n = *slot;
    if (!n || astNoRoomFor(n)) return;
    if (n->type == AST_VAR_DECL || n->type == AST_TYPE_DECL || n->type == AST_CONST_DECL) return;
    if (n->type == AST_PROCEDURE_DECL || n->type == AST_FUNCTION_DECL) {
        PasAbsScope inner = *sc;
        int kept = 0;
        for (int i = 0; i < inner.count; i++) {
            if (!pasRoutineOwnsName(n, inner.names[i])) {
                inner.names[kept] = inner.names[i];
                inner.repl[kept] = inner.repl[i];
                inner.wtarget[kept] = inner.wtarget[i];
                inner.wcast[kept] = inner.wcast[i];
                kept++;
            }
        }
        inner.count = kept;
        AST *block = (n->type == AST_FUNCTION_DECL) ? n->extra : n->right;
        if (block) pasLowerAbsoluteAt(n->type == AST_FUNCTION_DECL ? &n->extra : &n->right, &inner);
        return;
    }
    if (n->type == AST_BLOCK || n->type == AST_UNIT) {
        PasAbsScope inner = *sc;
        int before = inner.count;
        if (n->type == AST_UNIT) {
            pasAbsoluteCollect(n->extra, &inner);
            if (n->left) pasLowerAbsoluteAt(&n->left, &inner);
            if (n->extra) pasLowerAbsoluteAt(&n->extra, &inner);
            if (n->right) pasLowerAbsoluteAt(&n->right, &inner);
        } else if (n->child_count > 0) {
            pasAbsoluteCollect(n->children[0], &inner);
        }
        for (int i = 0; n->type == AST_BLOCK && i < n->child_count; i++) {
            if (n->children[i]) pasLowerAbsoluteAt(&n->children[i], &inner);
        }
        pasAbsoluteFree(&inner, before);
        return;
    }
    /* a write to an ordinal over another: v := e is target := U(e), and
     * Inc(v[, k]) / Dec(v[, k]) is target := U(T(target) +/- k) */
    if (n->type == AST_ASSIGN) {
        int wi = pasAbsIndex(sc, n->left);
        if (wi >= 0 && sc->wtarget[wi]) {
            if (n->right) pasLowerAbsoluteAt(&n->right, sc);
            freeAST(n->left);
            n->left = NULL;
            setLeft(n, copyAST(sc->wtarget[wi]));
            AST *rhs = n->right;
            n->right = NULL;
            setRight(n, pasMakeCast(sc->wcast[wi], rhs, nodeLine(n)));
            return;
        }
    }
    if (n->type == AST_PROCEDURE_CALL && !n->left && n->token && n->token->value && n->child_count >= 1 &&
        n->child_count <= 2 &&
        (strcasecmp(n->token->value, "inc") == 0 || strcasecmp(n->token->value, "dec") == 0)) {
        int wi = pasAbsIndex(sc, n->children[0]);
        if (wi >= 0 && sc->wtarget[wi]) {
            int line = nodeLine(n);
            bool inc = strcasecmp(n->token->value, "inc") == 0;
            AST *step = NULL;
            if (n->child_count == 2) {
                pasLowerAbsoluteAt(&n->children[1], sc);
                step = n->children[1];
                n->children[1] = NULL;
            } else {
                step = createNumberLiteral(1, TYPE_INTEGER, line);
            }
            AST *sum = createBinary(inc ? TOKEN_PLUS : TOKEN_MINUS, inc ? "+" : "-",
                                    createCall("ord", copyAST(sc->repl[wi]), TYPE_INTEGER, line), step, line);
            AST *assign = createAssignment(copyAST(sc->wtarget[wi]), pasMakeCast(sc->wcast[wi], sum, line), line);
            assign->parent = n->parent;
            freeAST(n);
            *slot = assign;
            return;
        }
    }
    /* a call through a variable of a routine type: v(x) */
    if (n->type == AST_PROCEDURE_CALL && !n->left && n->token && n->token->value) {
        for (int i = sc->count - 1; i >= 0; i--) {
            if (strcasecmp(sc->names[i], n->token->value) != 0) continue;
            if (sc->repl[i]->type != AST_VARIABLE) break;
            Token *named = newToken(TOKEN_IDENTIFIER, sc->repl[i]->token->value, n->token->line, n->token->column);
            freeToken(n->token);
            n->token = named;
            break;
        }
    }
    int ai = pasAbsIndex(sc, n);
    if (ai >= 0) {
        AST *r = copyAST(sc->repl[ai]);
        r->parent = n->parent;
        freeAST(n);
        *slot = r;
        return;
    }
    pasLowerAbsoluteKids(n, sc);
}

static bool pasTreeHasAbsolute(AST *n) {
    if (!n || astNoRoomFor(n)) return false;
    if (n->type == AST_VAR_DECL && n->is_absolute) return true;
    if (pasTreeHasAbsolute(n->left) || pasTreeHasAbsolute(n->right) || pasTreeHasAbsolute(n->extra)) return true;
    for (int i = 0; i < n->child_count; i++) {
        if (pasTreeHasAbsolute(n->children[i])) return true;
    }
    return false;
}

/* Those of the units' interfaces; NULL when there are none. */
static PSCAL_THREAD_LOCAL PasAbsScope *gUnitAbsolutes = NULL;

void pascalShareAbsoluteVariables(AST *interface_declarations) {
    if (!interface_declarations || !pasTreeHasAbsolute(interface_declarations)) return;
    if (!gUnitAbsolutes) gUnitAbsolutes = calloc(1, sizeof(*gUnitAbsolutes));
    if (gUnitAbsolutes) pasAbsoluteCollect(interface_declarations, gUnitAbsolutes);
}

void pascalForgetAbsoluteVariables(void) {
    if (gUnitAbsolutes) pasAbsoluteFree(gUnitAbsolutes, 0);
    free(gUnitAbsolutes);
    gUnitAbsolutes = NULL;
}

static void pasLowerAbsolute(AST *root) {
    if (!root || (!gUnitAbsolutes && !pasTreeHasAbsolute(root))) return;
    PasAbsScope sc = {0};
    if (gUnitAbsolutes) sc = *gUnitAbsolutes;
    pasLowerAbsoluteAt(&root, &sc);
}

static bool pasTreeHasUntypedParams(AST *n) {
    if (!n || astNoRoomFor(n)) return false;
    if (n->type == AST_VAR_DECL && n->untyped_param) return true;
    if (pasTreeHasUntypedParams(n->left) || pasTreeHasUntypedParams(n->right) || pasTreeHasUntypedParams(n->extra)) {
        return true;
    }
    for (int i = 0; i < n->child_count; i++) {
        if (pasTreeHasUntypedParams(n->children[i])) return true;
    }
    return false;
}

static PSCAL_THREAD_LOCAL bool gPasUntypedSeen = false;   /* a unit or the program declares one */

static void pasLowerUntypedParams(AST *root) {
    if (!root) return;
    if (pasTreeHasUntypedParams(root)) gPasUntypedSeen = true;
    if (!gPasUntypedSeen) return;
    PasUntypedScope sc;
    sc.count = 0;
    pasLowerUntypedAt(&root, &sc);
}

void pascalLowerUnit(AST *unitRoot) {
    if (!unitRoot) {
        return;
    }
    if (astContainsExceptions(unitRoot)) {
        /* The unit's code names the two exception globals before the program
         * that declares them has been analysed. */
        gUnitUsesExceptions = true;
        if (!lookupGlobalSymbol("__pas_exc_pending")) {
            insertGlobalSymbol("__pas_exc_pending", TYPE_BOOLEAN, NULL);
        }
        if (!lookupGlobalSymbol("__pas_exc_message")) {
            insertGlobalSymbol("__pas_exc_message", TYPE_STRING, NULL);
        }
        if (!lookupGlobalSymbol("__pas_exc_class")) {
            insertGlobalSymbol("__pas_exc_class", TYPE_STRING, NULL);
        }
    }
    gPasUntypedUnit = (unitRoot->token && unitRoot->token->value) ? unitRoot->token->value : NULL;
    pasLowerAbsolute(unitRoot);
    pasLowerUntypedParams(unitRoot);
    gPasUntypedUnit = NULL;
    AST *savedRoot = gDesugarRoot;
    gDesugarRoot = unitRoot;
    AST *lowered = desugarNode(unitRoot, TYPE_VOID, THROW_MODE_RETURN);
    (void)lowered; /* a unit's root is never replaced */
    gDesugarRoot = savedRoot;
}

void pascalPerformSemanticAnalysis(AST *root) {
    if (!root) {
        return;
    }

    ensureRegistry();
    ensureExceptionGlobals(root);
    gDesugarRoot = root;
    gExitCodeDeclared = false;
    AST *mainBlock = (root->type == AST_PROGRAM) ? root->right : NULL;
    AST *mainBody = (mainBlock && mainBlock->child_count > 1) ? mainBlock->children[1] : NULL;
    if (mainBody && mainBody->type == AST_COMPOUND && !lookupGlobalSymbol("exitcode") &&
        astNamesVariable(mainBlock, "ExitCode")) {
        AST *decls = getDeclsCompound(root);
        bool declared = false;
        for (int i = 0; decls && !declared && i < decls->child_count; i++) {
            AST *child = decls->children[i];
            if (!child || (child->type != AST_VAR_DECL && child->type != AST_CONST_DECL)) continue;
            if (child->type == AST_CONST_DECL) {
                declared = child->token && child->token->value && strcasecmp(child->token->value, "ExitCode") == 0;
                continue;
            }
            for (int j = 0; j < child->child_count; j++) {
                AST *varNode = child->children[j];
                if (varNode && varNode->token && varNode->token->value &&
                    strcasecmp(varNode->token->value, "ExitCode") == 0) {
                    declared = true;
                }
            }
        }
        if (!declared && forInDeclareHidden(decls, "exitcode", TYPE_INTEGER, NULL, 0)) {
            gExitCodeDeclared = true;
        }
    }
    if (mainBlock && !lookupGlobalSymbol("randseed") && astNamesVariable(mainBlock, "RandSeed")) {
        AST *decls = getDeclsCompound(root);
        if (!declsDeclare(decls, "RandSeed")) {
            bool ownRandom = declsDeclare(decls, "Random") || declsDeclare(decls, "Randomize");
            rewriteRandSeedUses(mainBlock, ownRandom);
        }
    }
    pasLowerAbsolute(root);
    pasLowerUntypedParams(root);
    gPasUntypedSeen = false;
    gProgramRoot = desugarNode(root, TYPE_VOID, THROW_MODE_RETURN);
    if (gExitCodeDeclared && mainBody) {
        int line = nodeLine(mainBody);
        AST *halt = createCallStatement("halt", createVarRef("exitcode", TYPE_INTEGER, NULL, line), line);
        AST *test = createBinary(TOKEN_NOT_EQUAL, "<>", createVarRef("exitcode", TYPE_INTEGER, NULL, line),
                                 createNumberLiteral(0, TYPE_INTEGER, line), line);
        AST *atEnd = newASTNode(AST_IF, NULL);
        setLeft(atEnd, test);
        setRight(atEnd, halt);
        addChild(mainBody, atEnd);
    }
    gExitCodeDeclared = false;
    gDesugarRoot = NULL;
    gUnitUsesExceptions = false;
    pascal_semantic_pass_active = 1;
    annotateTypes(gProgramRoot, NULL, gProgramRoot);
    pascal_semantic_pass_active = 0;

    validateEmbeddedRecordBases();
    markVirtualMethodsForInterfaces();

    analyzeClosureCaptures(gProgramRoot);
    checkClosureEscapes(gProgramRoot);

    if (gRegistryInitialized) {
        closureRegistryDestroy(&gClosureRegistry);
        gRegistryInitialized = false;
    }
    gProgramRoot = NULL;
}
