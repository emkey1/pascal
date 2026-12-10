#include "Pascal/semantic.h"

#include "core/globals.h"
#include "core/type_registry.h"
#include "ast/closure_registry.h"
#include "core/utils.h"
#include "symbol/symbol.h"
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>

static PSCAL_THREAD_LOCAL AST *gProgramRoot = NULL;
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
    if (!node) {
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

static AST *createPendingBreakNode(int line) {
    AST *ifBody = newASTNode(AST_COMPOUND, NULL);
    addChild(ifBody, newASTNode(AST_BREAK, NULL));

    AST *ifNode = newASTNode(AST_IF, NULL);
    setLeft(ifNode, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, line));
    setRight(ifNode, ifBody);
    return ifNode;
}

static AST *createThrowBreakBlock(AST *messageExpr, int line) {
    AST *block = newASTNode(AST_COMPOUND, NULL);
    addChild(block, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, line),
                                     messageExpr ? messageExpr : createStringLiteral("", TYPE_STRING, line),
                                     line));
    addChild(block, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, line),
                                     createBooleanLiteral(true, line),
                                     line));
    addChild(block, newASTNode(AST_BREAK, NULL));
    return block;
}

static AST *createThrowPendingBlock(AST *messageExpr, int line) {
    AST *block = newASTNode(AST_COMPOUND, NULL);
    addChild(block, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, line),
                                     messageExpr ? messageExpr : createStringLiteral("", TYPE_STRING, line),
                                     line));
    addChild(block, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, line),
                                     createBooleanLiteral(true, line),
                                     line));
    return block;
}

static AST *rewriteExceptionMessageReferences(AST *node, const char *handlerName) {
    if (!node || !handlerName) {
        return node;
    }

    if (node->type == AST_FIELD_ACCESS &&
        node->token && node->token->value &&
        strcasecmp(node->token->value, "Message") == 0 &&
        node->left &&
        node->left->type == AST_VARIABLE &&
        node->left->token && node->left->token->value &&
        strcasecmp(node->left->token->value, handlerName) == 0) {
        int line = nodeLine(node);
        AST *replacement = createVarRef("__pas_exc_message", TYPE_STRING, NULL, line);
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
            node->children[i] = newChild;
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
    if (!node) {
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

static void appendGuardedTryStatements(AST *target, AST *block) {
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
            addChild(target, createPendingBreakNode(nodeLine(child)));
        }
        block->child_count = 0;
        freeAST(block);
        return;
    }

    addChild(target, block);
    addChild(target, createPendingBreakNode(nodeLine(block)));
}

static AST *resolveRecordTypeForWithTarget(AST *target) {
    if (!target) {
        return NULL;
    }

    AST *typeNode = target->type_def;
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
    AST *resolved = resolveTypeAliasLocal(recordType);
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

static AST *rewriteWithFieldReferences(AST *node, AST *recordExpr, AST *recordType) {
    if (!node) {
        return NULL;
    }

    if (node->type == AST_FUNCTION_DECL || node->type == AST_PROCEDURE_DECL || node->type == AST_WITH) {
        return node;
    }

    if (node->type == AST_PROCEDURE_CALL && !node->left && node->token && node->token->value) {
        Symbol *sym = resolveProcedureSymbolInScope(node->token->value, node, gProgramRoot);
        if (!sym && findRecordMethod(recordType, node->token->value)) {
            setLeft(node, copyAST(recordExpr));
        }
    }

    if (node->type == AST_VARIABLE && node->token && node->token->value) {
        AST *decl = findStaticDeclarationInAST(node->token->value, node, gProgramRoot);
        if (!decl) {
            AST *fieldDecl = findRecordFieldDecl(recordType, node->token->value);
            if (fieldDecl) {
                AST *fieldAccess = newASTNode(AST_FIELD_ACCESS, node->token);
                setLeft(fieldAccess, copyAST(recordExpr));
                setTypeAST(fieldAccess, fieldDecl->var_type);
                fieldAccess->type_def = fieldDecl->right;
                freeAST(node);
                return fieldAccess;
            }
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
            node->children[i] = newChild;
            if (newChild) {
                newChild->parent = node;
            }
        }
    }

    return node;
}

static AST *desugarWithNode(AST *node) {
    if (!node) {
        return NULL;
    }

    AST *target = node->left;
    AST *body = node->right;
    node->left = NULL;
    node->right = NULL;

    AST *recordType = resolveRecordTypeForWithTarget(target);
    if (!recordType || recordType->type != AST_RECORD_TYPE) {
        fprintf(stderr, "Type error: WITH target must be a record expression.\n");
        pascal_semantic_error_count++;
    } else if (body) {
        AST *rewritten = rewriteWithFieldReferences(body, target, recordType);
        if (rewritten != body) {
            body = rewritten;
        }
    }

    freeAST(target);
    free(node);
    return body ? body : newASTNode(AST_NOOP, NULL);
}

/* An uncaught raise ends the program. A raise only sets the pending flag and
 * returns, and the try around the call (in this routine or a caller) tests
 * the flag after the statement; with no try open nothing ever tested it and
 * the program ran on with its stores skipped. So each try body is bracketed
 * by __pas_try_enter and __pas_try_leave, which count the open try blocks in
 * the VM, and __pas_raise_check(message) is called where an exception leaves
 * a routine: with none open it ends the program with the message.
 *
 * gTryNesting is how many try bodies of the current routine enclose the
 * statement being lowered; an `exit` there leaves them all first. */
static PSCAL_THREAD_LOCAL int gTryNesting = 0;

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

static AST *createRaiseCheck(int line) {
    return createCallStatement("__pas_raise_check",
                               createVarRef("__pas_exc_message", TYPE_STRING, NULL, line), line);
}

static AST *desugarTryNode(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode) {
    AST *tryBlock = node->left;
    AST *handlerNode = node->right;
    AST *handlerBody = NULL;
    AST *handlerVar = NULL;
    int labelLine = 0;
    bool isFinally = false;

    node->left = NULL;
    node->right = NULL;

    if (tryBlock) {
        labelLine = nodeLine(tryBlock);
        gTryNesting++;
        tryBlock = desugarNode(tryBlock, currentFunctionType, THROW_MODE_TRY_BREAK);
        gTryNesting--;
    }

    if (handlerNode) {
        isFinally = handlerNode->type == AST_FINALLY;
        handlerVar = handlerNode->left;
        handlerNode->left = NULL;
        handlerBody = handlerNode->right;
        handlerNode->right = NULL;
        freeAST(handlerNode);
    }

    ThrowDesugarMode handlerThrowMode =
        (throwMode == THROW_MODE_RETURN) ? THROW_MODE_RETURN : THROW_MODE_PROPAGATE_PENDING;

    if (handlerBody) {
        handlerBody = desugarNode(handlerBody, currentFunctionType, handlerThrowMode);
    }
    if (!isFinally && handlerVar && handlerVar->token && handlerVar->token->value && handlerBody) {
        handlerBody = rewriteExceptionMessageReferences(handlerBody, handlerVar->token->value);
    }
    if (handlerVar) {
        freeAST(handlerVar);
    }

    AST *result = newASTNode(AST_COMPOUND, NULL);
    addChild(result, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine),
                                      createBooleanLiteral(false, labelLine),
                                      labelLine));
    addChild(result, createAssignment(createVarRef("__pas_exc_message", TYPE_STRING, NULL, labelLine),
                                      createStringLiteral("", TYPE_STRING, labelLine),
                                      labelLine));

    AST *loopBody = newASTNode(AST_COMPOUND, NULL);
    appendGuardedTryStatements(loopBody, tryBlock);
    AST *repeatNode = newASTNode(AST_REPEAT, NULL);
    setLeft(repeatNode, loopBody);
    setRight(repeatNode, createBooleanLiteral(true, labelLine));
    addChild(result, createCallStatement("__pas_try_enter", NULL, labelLine));
    addChild(result, repeatNode);
    addChild(result, createCallStatement("__pas_try_leave", NULL, labelLine));

    if (isFinally) {
        appendStatementsFromBlock(result, handlerBody);

        /* The finally part has run; an exception still pending goes on to
         * the next try out, and ends the program if there is none. */
        AST *uncaughtIf = newASTNode(AST_IF, NULL);
        setLeft(uncaughtIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
        setRight(uncaughtIf, createRaiseCheck(labelLine));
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
        AST *ifBody = newASTNode(AST_COMPOUND, NULL);
        addChild(ifBody, createAssignment(createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine),
                                          createBooleanLiteral(false, labelLine),
                                          labelLine));
        appendStatementsFromBlock(ifBody, handlerBody);

        AST *catchIf = newASTNode(AST_IF, NULL);
        setLeft(catchIf, createVarRef("__pas_exc_pending", TYPE_BOOLEAN, NULL, labelLine));
        setRight(catchIf, ifBody);
        addChild(result, catchIf);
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
    if (!expr) {
        /* A bare `raise;` re-raises: the pending message is kept. */
        messageExpr = createVarRef("__pas_exc_message", TYPE_STRING, NULL, line);
    } else if (expr->type == AST_STRING || expr->var_type == TYPE_STRING ||
               expr->var_type == TYPE_CHAR) {
        /* Any string or char expression is the message. Only a literal used
         * to be kept: `raise s`, `raise 'a' + s` or a function's result was
         * freed unevaluated, so E.Message was empty and a mistake in it was
         * never reported. */
        messageExpr = expr;
        expr = NULL;
    } else {
        if (expr->var_type == TYPE_UNKNOWN || expr->var_type == TYPE_VOID) {
            /* No type: an undeclared name (`raise nosuch`, `raise foo.bar('x')`,
             * `raise Exception.Create('x')`; PSCAL has no classes) or a
             * procedure. Name the leftmost identifier. */
            AST *head = expr;
            while (head->left) head = head->left;
            const char *name = (head->token && head->token->value) ? head->token->value : "?";
            fprintf(stderr, "L%d: raise needs a string message; '%s' is undeclared or has no value.\n",
                    line, name);
        } else {
            fprintf(stderr, "L%d: raise needs a string message, not %s.\n", line,
                    varTypeToString(expr->var_type));
        }
        pascal_semantic_error_count++;
        freeAST(expr);
        messageExpr = createStringLiteral("", TYPE_STRING, line);
    }

    if (throwMode == THROW_MODE_TRY_BREAK) {
        AST *result = createThrowBreakBlock(messageExpr, line);
        free(node);
        return result;
    }

    if (throwMode == THROW_MODE_PROPAGATE_PENDING) {
        AST *result = createThrowPendingBlock(messageExpr, line);
        free(node);
        return result;
    }

    AST *result = newASTNode(AST_COMPOUND, NULL);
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

static AST *desugarNode(AST *node, VarType currentFunctionType, ThrowDesugarMode throwMode) {
    if (!node) {
        return NULL;
    }

    if (node->type == AST_TRY) {
        return desugarTryNode(node, currentFunctionType, throwMode);
    }

    if (node->type == AST_THROW) {
        return desugarThrowNode(node, currentFunctionType, throwMode);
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
            node->children[i] = newChild;
            if (newChild) {
                newChild->parent = node;
            }
        }
    }

    if (node->type == AST_WITH) {
        return desugarWithNode(node);
    }

    if (node->type == AST_FOR_IN) {
        return desugarForInNode(node);
    }

    if (gTryNesting > 0 && node->type == AST_PROCEDURE_CALL && node->child_count == 0 &&
        node->token && node->token->value && strcasecmp(node->token->value, "exit") == 0) {
        int line = nodeLine(node);
        AST *leaving = newASTNode(AST_COMPOUND, NULL);
        for (int i = 0; i < gTryNesting; i++) {
            addChild(leaving, createCallStatement("__pas_try_leave", NULL, line));
        }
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
 * array is read in place, so it must be something that can be indexed; a
 * string that is not a plain variable is evaluated once into a hidden
 * variable. */
static PSCAL_THREAD_LOCAL AST *gDesugarRoot = NULL;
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

static bool forInDeclareHidden(AST *decls, const char *name, VarType type, int line) {
    AST *typeNode = cloneTypeForVar(type, NULL, line);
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
    fprintf(stderr, "L%d: Type error: %s\n", nodeLine(node), msg);
    pascal_semantic_error_count++;
    freeAST(node);
    return newASTNode(AST_NOOP, NULL);
}

static bool forInSetBounds(AST *loopVar, AST *collection, int line, AST **first, AST **last) {
    VarType vt = loopVar->var_type;
    if (vt == TYPE_ENUM) {
        AST *enumType = resolveTypeAliasLocal(loopVar->type_def);
        if (enumType && enumType->type == AST_TYPE_DECL && enumType->left) {
            enumType = resolveTypeAliasLocal(enumType->left);
        }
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
        *first = createNumberLiteral(0, TYPE_INTEGER, line);
        *last = createNumberLiteral(255, TYPE_INTEGER, line);
        return true;
    }
    return false;
}

static AST *desugarForInNode(AST *node) {
    int line = nodeLine(node);
    AST *loopVar = (node->child_count > 0) ? node->children[0] : NULL;
    AST *collection = node->left;
    AST *body = node->extra;
    if (!loopVar || !collection || !body) {
        return forInError(node, "FOR ... IN is incomplete.");
    }

    VarType ct = collection->var_type;
    bool isString = (ct == TYPE_STRING || ct == TYPE_UNICODE_STRING);
    if (ct != TYPE_ARRAY && ct != TYPE_SET && !isString) {
        return forInError(node, "FOR ... IN needs an array, a set or a string to go through.");
    }

    if (ct == TYPE_SET) {
        AST *first = NULL, *last = NULL;
        if (!forInSetBounds(loopVar, collection, line, &first, &last)) {
            return forInError(node, "FOR ... IN over a set needs a loop variable of an enumerated type, Char, Boolean or an integer type.");
        }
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
        return loop;
    }

    bool indexable = (collection->type == AST_VARIABLE || collection->type == AST_FIELD_ACCESS ||
                      collection->type == AST_ARRAY_ACCESS || collection->type == AST_DEREFERENCE);
    if (ct == TYPE_ARRAY && !indexable) {
        return forInError(node, "FOR ... IN over an array needs a variable, a field or an element, not a computed value.");
    }
    if (ct == TYPE_ARRAY) {
        AST *arrType = resolveTypeAliasLocal(collection->type_def);
        if (arrType && arrType->type == AST_TYPE_DECL && arrType->left) {
            arrType = resolveTypeAliasLocal(arrType->left);
        }
        if (arrType && arrType->type == AST_ARRAY_TYPE && arrType->child_count > 1) {
            return forInError(node, "FOR ... IN goes through one dimension; index the array down to one first.");
        }
    }

    AST *decls = forInScopeDecls(node);
    char indexName[48];
    int id = ++gForInCounter;
    snprintf(indexName, sizeof(indexName), "__forin_index_%d", id);
    if (!forInDeclareHidden(decls, indexName, TYPE_INTEGER, line)) {
        return forInError(node, "FOR ... IN is not supported here.");
    }

    AST *prelude = NULL;
    if (isString && !indexable) {
        char holdName[48];
        snprintf(holdName, sizeof(holdName), "__forin_string_%d", id);
        if (!forInDeclareHidden(decls, holdName, ct, line)) {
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
    setTypeAST(element, loopVar->var_type);

    AST *loopBody = newASTNode(AST_COMPOUND, NULL);
    addChild(loopBody, createAssignment(loopVar, element, line));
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
    bool hasPending = gUnitUsesExceptions && lookupGlobalSymbol("__pas_exc_pending") != NULL;
    bool hasMessage = gUnitUsesExceptions && lookupGlobalSymbol("__pas_exc_message") != NULL;
    for (int i = 0; i < decls->child_count; i++) {
        AST *child = decls->children[i];
        if (!child || child->type != AST_VAR_DECL) {
            continue;
        }
        for (int j = 0; j < child->child_count; j++) {
            AST *varNode = child->children[j];
            if (!varNode || !varNode->token || !varNode->token->value) {
                continue;
            }
            if (strcasecmp(varNode->token->value, "__pas_exc_pending") == 0) {
                hasPending = true;
            } else if (strcasecmp(varNode->token->value, "__pas_exc_message") == 0) {
                hasMessage = true;
            }
        }
    }

    if (!hasPending) {
        AST *pendingDecl = newASTNode(AST_VAR_DECL, NULL);
        Token *pendingTok = newToken(TOKEN_IDENTIFIER, "__pas_exc_pending", 0, 0);
        AST *pendingVar = newASTNode(AST_VARIABLE, pendingTok);
        setTypeAST(pendingVar, TYPE_BOOLEAN);
        addChild(pendingDecl, pendingVar);
        setRight(pendingDecl, cloneTypeForVar(TYPE_BOOLEAN, NULL, 0));
        setTypeAST(pendingDecl, TYPE_BOOLEAN);
        setLeft(pendingDecl, createBooleanLiteral(false, 0));
        addChild(decls, pendingDecl);
    }

    if (!hasMessage) {
        AST *messageDecl = newASTNode(AST_VAR_DECL, NULL);
        Token *messageTok = newToken(TOKEN_IDENTIFIER, "__pas_exc_message", 0, 0);
        AST *messageVar = newASTNode(AST_VARIABLE, messageTok);
        setTypeAST(messageVar, TYPE_STRING);
        addChild(messageDecl, messageVar);
        setRight(messageDecl, cloneTypeForVar(TYPE_STRING, NULL, 0));
        setTypeAST(messageDecl, TYPE_STRING);
        setLeft(messageDecl, createStringLiteral("", TYPE_STRING, 0));
        addChild(decls, messageDecl);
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
    if (!resolvedInterface || resolvedInterface->type != AST_INTERFACE) {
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
            fprintf(stderr, "Type error: record '%s' inherit target must resolve to a record type.\n", recordName);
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
    if (!node || !func || !captures) {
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
    if (!node) {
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
    if (!node) {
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
    }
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
    gProgramRoot = desugarNode(root, TYPE_VOID, THROW_MODE_RETURN);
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
