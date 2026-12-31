// parser.c
// The parsing routines for pscal

#include "core/preproc.h"
#include "Pascal/opt.h"
#include "Pascal/semantic.h"
#include "core/list.h"
#include "compiler/compiler.h"
#include "Pascal/parser.h"
#include "core/type_registry.h"
#include "core/utils.h"
#include "core/types.h"
#include "core/globals.h"
#include "backend_ast/builtin.h"
#include "symbol/symbol.h"
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#include <string.h>
#include <math.h>
#include <strings.h>
#include <limits.h>
#include <stdint.h>
#include "common/path_virtualization.h"
#include "common/stack_guard.h"

/* The program or a unit it loads names SysUtils in a uses clause: its
 * runtime errors are exceptions, as in Free Pascal (__pas_sysutils_on at the
 * start of the program). SysUtils loaded only because the program calls one
 * of its routines does not count. */
static PSCAL_THREAD_LOCAL bool gPascalUsesSysUtils = false;
/* The warning that PSCAL's own units aren't where they should be is out. */
static PSCAL_THREAD_LOCAL bool gToldOfMissingUnits = false;


// Define the helper function *only* when DEBUG is enabled
// No 'static inline' needed here as it's defined only once in this file.
#ifdef DEBUG
void eatDebugWrapper(Parser *parser_ptr, TokenType expected_token_type, const char* func_name) {
    // Test print BEFORE the main fprintf
    fprintf(stderr, "[DEBUG eatDebugWrapper] ENTERED from %s. Expecting: %s. Current token type: %s.\n",
            func_name,
            tokenTypeToString(expected_token_type),
            parser_ptr->current_token ? tokenTypeToString(parser_ptr->current_token->type) : "NULL_TOKEN_TYPE");
    fflush(stderr);

    if (dumpExec) {
        // This is the original complex fprintf that might be hanging
        fprintf(stderr, "[DEBUG eat()] Called from %s() - Expecting: %s, Got: %s ('%s') at Line %d, Col %d\n",
                 func_name, tokenTypeToString(expected_token_type),
                 parser_ptr->current_token ? tokenTypeToString(parser_ptr->current_token->type) : "NULL_TOKEN_TYPE", // Added NULL check
                 (parser_ptr->current_token && parser_ptr->current_token->value) ? parser_ptr->current_token->value : "NULL_TOKEN_VALUE", // Added NULL check
                 parser_ptr->current_token ? parser_ptr->current_token->line : -1, // Added NULL check
                 parser_ptr->current_token ? parser_ptr->current_token->column : -1); // Added NULL check
        fflush(stderr); // Crucial

        if (parser_ptr->current_token && parser_ptr->current_token->type != expected_token_type) { // Added NULL check
             fprintf(stderr, "[DEBUG eat(): *** TOKEN MISMATCH DETECTED by wrapper before calling original eat() ***\n");
             fflush(stderr);
        }
    }

    // Test print AFTER the main fprintf
    fprintf(stderr, "[DEBUG eatDebugWrapper] Calling eatInternal.\n");
    fflush(stderr);

    eatInternal(parser_ptr, expected_token_type);

    fprintf(stderr, "[DEBUG eatDebugWrapper] RETURNED from eatInternal.\n");
    fflush(stderr);
}
#endif // DEBUG

AST *parseWriteArgument(Parser *parser);
static AST *parseWriteStrArgumentList(Parser *parser);
static AST *pascalRewriteWriteStr(Parser *parser, AST *call);
static AST *parseStrArgumentList(Parser *parser);
AST *spawnStatement(Parser *parser);
AST *joinStatement(Parser *parser);
static AST *labelDeclarationBlock(Parser *parser);
static bool tokenTerminatesStatement(TokenType type);
static bool tokenTypeIsIdentifierLike(TokenType type);
static bool tokenIsIdentifierLike(const Token *token);
static bool currentTokenIsIdentifierLike(Parser *parser);
static AST *parseInterfaceType(Parser *parser);
static AST *parseInterfaceMethod(Parser *parser, bool isFunction);
static void registerRecordMethods(Parser *parser, const char *recordName, AST *recordType);
static void adoptRoutineParameters(AST *routine, AST *params);
static Token *parseQualifiedRoutineName(Parser *parser, const char *missingNameError);
static AST *parseTypeAssertionTarget(Parser *parser, TokenType keywordToken);
static AST *parseRecordFieldDecl(Parser *parser);
static AST *parseRecordEmbeddedBase(Parser *parser, AST *recordNode);
static void assignRecordFieldSlots(AST *fieldDecl, int baseSlot);
static bool parseVariantRecordSection(Parser *parser, AST *recordNode, int *slotCursor);
static bool parseRecordMembers(Parser *parser, AST *recordNode, TokenType terminator, int *slotCursor);
static AST *parseStatementListUntil(Parser *parser, TokenType terminator, const char *contextName);
static AST *parseStatementListUntilEither(Parser *parser, TokenType terminatorA, TokenType terminatorB, const char *contextName);
static void errorParserAt(int line, int column, const char *msg);
static void errorParserHere(Parser *parser, const char *msg);
static void refuseDeepNesting(Parser *parser);
static char *parseUsesUnitName(Parser *parser);
static AST *tryStatement(Parser *parser);
static AST *parseAnonymousSpawnProcedure(Parser *parser);
static AST *parseAnonymousRoutineLiteral(Parser *parser);
static AST *raiseStatement(Parser *parser);
static AST *withStatement(Parser *parser);
static AST *parsePostfixSelectors(Parser *parser, AST *node);
static AST *parsePostfixHelperTail(Parser *parser, AST *node);
static AST *parseRecordConstructor(Parser *parser);
static AST *cloneBuiltinTypeNode(VarType type, int line);
static AST *inferInlineForVarType(AST *expr, int line);
static bool routineDeclGroupHasName(AST *declGroup, const char *name);
static bool parserCurrentRoutineShadowsBuiltin(Parser *parser, const char *name);
static bool tokenCanStartSubrangeType(TokenType type);
AST *parseEnumDefinition(Parser *parser, Token* enumTypeNameToken);
static AST *parseSubrangeType(Parser *parser);
static bool validateSubrangeBounds(Parser *parser, const Value *lower, const Value *upper, VarType *resolvedType);

static void appendDependencyPath(Parser *parser, const char *path) {
    if (!parser || !parser->dependency_paths || !path || !*path) {
        return;
    }

    char *canonical = realpath(path, NULL);
    const char *to_store = canonical ? canonical : path;

    for (ListNode *node = parser->dependency_paths->head; node; node = node->next) {
        if (strcmp(node->value, to_store) == 0) {
            if (canonical) free(canonical);
            return;
        }
    }

    listAppend(parser->dependency_paths, to_store);
    if (canonical) free(canonical);
}

static void noteIncludedFile(const char *path, void *ctx) {
    appendDependencyPath((Parser *)ctx, path);
}

/* The text of a unit that was found; the program ends here when it cannot be read. */
static char *readUnitFile(const char *path) {
    char *text = pscalReadTextFile(path, NULL);
    if (!text) {
        fprintf(stderr, "Error reading unit file '%s': %s.\n", path, strerror(errno));
        pascalParseStop();
    }
    return text;
}

/* The unit's text, `buf`, ready to be parsed: marked as this file's, with its {$I file} includes in it. They are found
 * beside the unit, and each joins the dependency list, so that the bytecode cache sees a change to it. */
static char *expandUnitIncludes(char *buf, const char *unit_path, Parser *deps) {
    char dir[PATH_MAX];
    const char *slash = unit_path ? strrchr(unit_path, '/') : NULL;
    if (slash && (size_t)(slash - unit_path) < sizeof(dir)) {
        memcpy(dir, unit_path, (size_t)(slash - unit_path));
        dir[slash - unit_path] = '\0';
    } else {
        snprintf(dir, sizeof(dir), ".");
    }
    size_t length = strlen(buf);
    char *marked = malloc(PSCAL_PLACE_MARK_SIZE + length + 1);
    if (!marked) pascalParseStop();
    pscalPlaceMark(marked, pscalLineIn(unit_path, 1), 1);
    strcat(marked, buf);
    free(buf);
    char *expanded = expandPascalIncludes(marked, dir, noteIncludedFile, deps);
    if (!expanded) return marked;
    free(marked);
    return expanded;
}

static AST *cloneBuiltinTypeNode(VarType type, int line) {
    const char *type_name = NULL;

    if (type == TYPE_INTEGER || type == TYPE_REAL) {
        type_name = (type == TYPE_INTEGER) ? "integer" : "double";
    } else {
        type_name = builtinPascalTypeName(type);
    }

    if (!type_name) {
        return NULL;
    }

    Token *type_tok = newToken(TOKEN_IDENTIFIER, type_name, line, 0);
    if (!type_tok) {
        pascalParseStop();
    }
    AST *type_node = newASTNode(AST_TYPE_IDENTIFIER, type_tok);
    if (!type_node) {
        freeToken(type_tok);
        pascalParseStop();
    }
    setTypeAST(type_node, type);
    freeToken(type_tok);
    return type_node;
}

static AST *inferInlineForVarType(AST *expr, int line) {
    if (!expr) {
        return cloneBuiltinTypeNode(TYPE_INTEGER, line);
    }

    if (expr->type_def) {
        AST *copy = copyAST(expr->type_def);
        if (copy) {
            return copy;
        }
    }

    if (expr->var_type != TYPE_UNKNOWN && expr->var_type != TYPE_VOID) {
        AST *builtin = cloneBuiltinTypeNode(expr->var_type, line);
        if (builtin) {
            return builtin;
        }
    }

    return cloneBuiltinTypeNode(TYPE_INTEGER, line);
}

static bool tokenCanStartSubrangeType(TokenType type) {
    return type == TOKEN_INTEGER_CONST ||
           type == TOKEN_HEX_CONST ||
           type == TOKEN_STRING_CONST ||
           type == TOKEN_TRUE ||
           type == TOKEN_FALSE ||
           type == TOKEN_PLUS ||
           type == TOKEN_MINUS;
}

static bool validateSubrangeBounds(Parser *parser, const Value *lower, const Value *upper, VarType *resolvedType) {
    if (!lower || !upper || !resolvedType) {
        return false;
    }

    if (!isOrdinalType(lower->type) || !isOrdinalType(upper->type)) {
        errorParser(parser, "Subrange bounds must be ordinal constant expressions");
        return false;
    }

    if (lower->type == TYPE_ENUM || upper->type == TYPE_ENUM) {
        if (lower->type != TYPE_ENUM || upper->type != TYPE_ENUM) {
            errorParser(parser, "Subrange bounds must use the same ordinal type");
            return false;
        }
        const EnumObj *lower_enum_obj = PSCAL_VALUE_PTR(*lower, EnumObj);
        const EnumObj *upper_enum_obj = PSCAL_VALUE_PTR(*upper, EnumObj);
        if (!lower_enum_obj || !upper_enum_obj ||
            !lower_enum_obj->enum_name || !upper_enum_obj->enum_name ||
            strcmp(lower_enum_obj->enum_name, upper_enum_obj->enum_name) != 0) {
            errorParser(parser, "Subrange enum bounds must belong to the same enum type");
            return false;
        }
        if (lower_enum_obj->ordinal > upper_enum_obj->ordinal) {
            errorParser(parser, "Subrange lower bound exceeds upper bound");
            return false;
        }
        *resolvedType = TYPE_ENUM;
        return true;
    }

    if (lower->type == TYPE_CHAR || upper->type == TYPE_CHAR) {
        if (lower->type != TYPE_CHAR || upper->type != TYPE_CHAR) {
            errorParser(parser, "Subrange bounds must use the same ordinal type");
            return false;
        }
        if (AS_CHAR(*lower) > AS_CHAR(*upper)) {
            errorParser(parser, "Subrange lower bound exceeds upper bound");
            return false;
        }
        *resolvedType = TYPE_CHAR;
        return true;
    }

    if (lower->type == TYPE_BOOLEAN || upper->type == TYPE_BOOLEAN) {
        if (lower->type != TYPE_BOOLEAN || upper->type != TYPE_BOOLEAN) {
            errorParser(parser, "Subrange bounds must use the same ordinal type");
            return false;
        }
        if ((VAL_INT(*lower) ? 1 : 0) > (VAL_INT(*upper) ? 1 : 0)) {
            errorParser(parser, "Subrange lower bound exceeds upper bound");
            return false;
        }
        *resolvedType = TYPE_BOOLEAN;
        return true;
    }

    if (!isIntlikeType(lower->type) || !isIntlikeType(upper->type)) {
        errorParser(parser, "Subrange bounds must use the same ordinal type");
        return false;
    }

    if (coerceToI64(lower, NULL, "subrange lower bound") >
        coerceToI64(upper, NULL, "subrange upper bound")) {
        errorParser(parser, "Subrange lower bound exceeds upper bound");
        return false;
    }

    *resolvedType = TYPE_INTEGER;
    return true;
}

static AST *parseSubrangeType(Parser *parser) {
    AST *lower = expression(parser);
    if (!lower || lower->type == AST_NOOP) {
        errorParser(parser, "Invalid lower bound expression for subrange type");
        if (lower) freeAST(lower);
        return NULL;
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_DOTDOT) {
        errorParser(parser, "Expected '..' in subrange type");
        freeAST(lower);
        return NULL;
    }
    eat(parser, TOKEN_DOTDOT);

    /* A simple expression, not a full one: in `P: set of 0..255 = [...]` and
     * `var v: 1..9 = 5` the `=` starts the initial value, it is not a
     * comparison inside the bound. */
    AST *upper = simpleExpression(parser);
    if (!upper || upper->type == AST_NOOP) {
        errorParser(parser, "Invalid upper bound expression for subrange type");
        freeAST(lower);
        if (upper) freeAST(upper);
        return NULL;
    }

    Value lowerValue = evaluateCompileTimeValue(lower);
    Value upperValue = evaluateCompileTimeValue(upper);
    VarType resolvedType = TYPE_UNKNOWN;
    bool ok = validateSubrangeBounds(parser, &lowerValue, &upperValue, &resolvedType);
    /* A part of an enumeration names it: a new variable must belong to it before anything is assigned. */
    const char *enumeration = ok && resolvedType == TYPE_ENUM ? AS_ENUM(lowerValue).enum_name : NULL;
    Token *name = enumeration ? newToken(TOKEN_IDENTIFIER, enumeration, 0, 0) : NULL;
    freeValue(&lowerValue);
    freeValue(&upperValue);
    if (!ok) {
        freeAST(lower);
        freeAST(upper);
        return NULL;
    }

    AST *range = newASTNode(AST_SUBRANGE, name);
    if (name) freeToken(name);
    setLeft(range, lower);
    setRight(range, upper);
    setTypeAST(range, resolvedType);
    return range;
}

static bool routineDeclGroupHasName(AST *declGroup, const char *name) {
    if (!declGroup || !name) {
        return false;
    }

    if (declGroup->type == AST_VAR_DECL) {
        for (int i = 0; i < declGroup->child_count; ++i) {
            AST *child = declGroup->children[i];
            if (!child) {
                continue;
            }
            if (child->type == AST_VARIABLE && child->token && child->token->value &&
                strcasecmp(child->token->value, name) == 0) {
                return true;
            }
            if (child->type == AST_ASSIGN && child->left &&
                child->left->type == AST_VARIABLE &&
                child->left->token && child->left->token->value &&
                strcasecmp(child->left->token->value, name) == 0) {
                return true;
            }
        }
        return false;
    }

    return declGroup->type == AST_CONST_DECL &&
           declGroup->token && declGroup->token->value &&
           strcasecmp(declGroup->token->value, name) == 0;
}

static bool parserCurrentRoutineShadowsBuiltin(Parser *parser, const char *name) {
    if (!parser || !parser->current_routine || !name) {
        return false;
    }

    AST *routine = parser->current_routine;

    for (int i = 0; i < routine->child_count; ++i) {
        if (routineDeclGroupHasName(routine->children[i], name)) {
            return true;
        }
    }

    if (routine->type == AST_FUNCTION_DECL && routine->token && routine->token->value) {
        if (strcasecmp(routine->token->value, name) == 0 ||
            strcasecmp("result", name) == 0) {
            return true;
        }
    }

    AST *blockNode = (routine->type == AST_PROCEDURE_DECL) ? routine->right : routine->extra;
    if (!blockNode || blockNode->type != AST_BLOCK || blockNode->child_count <= 0) {
        return false;
    }

    AST *declarationsNode = blockNode->children[0];
    if (!declarationsNode || declarationsNode->type != AST_COMPOUND) {
        return false;
    }

    for (int i = 0; i < declarationsNode->child_count; ++i) {
        if (routineDeclGroupHasName(declarationsNode->children[i], name)) {
            return true;
        }
    }

    return false;
}

static bool parserValueShadowsFunction(Parser *parser, AST *identifierNode);
static bool parserIdentifierResolvesToValue(Parser *parser, AST *identifierNode) {
    if (!parser || !identifierNode || identifierNode->type != AST_VARIABLE ||
        !identifierNode->token || !identifierNode->token->value) {
        return false;
    }

    const char *name = identifierNode->token->value;

    if (parserCurrentRoutineShadowsBuiltin(parser, name)) {
        return true;
    }
    /* A program's own constant or variable, in any enclosing declaration
     * section, hides a built-in function: `const MAX = 1000`. */
    if (parserValueShadowsFunction(parser, identifierNode)) {
        return true;
    }

    Symbol *globalSym = lookupGlobalSymbol(name);
    if (globalSym) {
        return true;
    }

    if (parser->current_routine) {
        AST *decl = findDeclarationInScope(name, parser->current_routine, identifierNode);
        if (decl && decl->type != AST_FUNCTION_DECL && decl->type != AST_PROCEDURE_DECL) {
            return true;
        }
    }

    return false;
}

typedef enum { NAME_NOT_HERE, NAME_IS_VALUE, NAME_IS_ROUTINE } NameBinding;

/* What `name` is in one declaration section: a variable or constant, a
 * routine, or not declared there. */
static NameBinding bindingInDeclarations(AST *decls, const char *name) {
    if (!decls || !name) return NAME_NOT_HERE;
    for (int i = astNextDeclaring(decls, name, 0); i < decls->child_count; i = astNextDeclaring(decls, name, i + 1)) {
        AST *decl = decls->children[i];
        if (!decl) continue;
        if (routineDeclGroupHasName(decl, name)) return NAME_IS_VALUE;
        if ((decl->type == AST_FUNCTION_DECL || decl->type == AST_PROCEDURE_DECL) &&
            decl->token && decl->token->value && strcasecmp(decl->token->value, name) == 0) {
            return NAME_IS_ROUTINE;
        }
    }
    return NAME_NOT_HERE;
}

static NameBinding bindingInRoutine(AST *routine, AST *decls, const char *name) {
    NameBinding b = bindingInDeclarations(decls, name);
    if (b != NAME_NOT_HERE || !routine) return b;
    for (int i = 0; i < routine->child_count; ++i) {
        if (routineDeclGroupHasName(routine->children[i], name)) return NAME_IS_VALUE;
    }
    return (routine->token && routine->token->value && strcasecmp(routine->token->value, name) == 0)
               ? NAME_IS_ROUTINE : NAME_NOT_HERE;
}

/* True when the nearest declaration of a bare name is a variable, parameter
 * or constant, which then hides a function of the same name declared further
 * out or in a unit: `var Sec: Word` with Math in use. */
static bool parserValueShadowsFunction(Parser *parser, AST *identifierNode) {
    if (!parser || !identifierNode || !identifierNode->token || !identifierNode->token->value) {
        return false;
    }
    const char *name = identifierNode->token->value;
    AST *routine = parser->current_routine;
    if (routine) {
        AST *body = (routine->type == AST_PROCEDURE_DECL) ? routine->right : routine->extra;
        AST *decls = (body && body->type == AST_BLOCK && body->child_count > 0) ? body->children[0] : NULL;
        NameBinding b = bindingInRoutine(routine, decls, name);
        if (b != NAME_NOT_HERE) return b == NAME_IS_VALUE;
    }
    for (int i = parser->open_scope_count - 1; i >= 0; --i) {
        if (i >= (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) continue;
        NameBinding b = bindingInRoutine(parser->open_scopes[i].routine, parser->open_scopes[i].decls, name);
        if (b != NAME_NOT_HERE) return b == NAME_IS_VALUE;
    }
    for (int i = 1; i >= 0; --i) {
        NameBinding b = bindingInDeclarations(parser->top_declarations[i], name);
        if (b != NAME_NOT_HERE) return b == NAME_IS_VALUE;
    }
    return false;
}

/* The variable or constant declaration a bare name refers to here, or NULL. */
static AST *valueDeclInSection(AST *decls, const char *name) {
    if (astNoRoomFor(decls)) return NULL;
    for (int i = 0; decls && i < decls->child_count; ++i) {
        AST *decl = decls->children[i];
        if (!decl) continue;
        if (decl->type == AST_COMPOUND) {
            AST *inner = valueDeclInSection(decl, name);
            if (inner) return inner;
            continue;
        }
        if (routineDeclGroupHasName(decl, name)) return decl;
        if ((decl->type == AST_FUNCTION_DECL || decl->type == AST_PROCEDURE_DECL) &&
            decl->token && decl->token->value && strcasecmp(decl->token->value, name) == 0) {
            return NULL;
        }
    }
    return NULL;
}

static AST *parserFindValueDecl(Parser *parser, const char *name) {
    AST *routine = parser->current_routine;
    if (routine) {
        AST *body = (routine->type == AST_PROCEDURE_DECL) ? routine->right : routine->extra;
        AST *decls = (body && body->type == AST_BLOCK && body->child_count > 0) ? body->children[0] : NULL;
        AST *d = valueDeclInSection(decls, name);
        if (d) return d;
    }
    for (int i = parser->open_scope_count - 1; i >= 0; --i) {
        if (i >= (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) continue;
        AST *d = valueDeclInSection(parser->open_scopes[i].decls, name);
        if (d) return d;
    }
    for (int i = 1; i >= 0; --i) {
        AST *d = valueDeclInSection(parser->top_declarations[i], name);
        if (d) return d;
    }
    return NULL;
}

static AST *resolveStaticArrayType(AST *t) {
    for (int guard = 0; t && guard < 16; guard++) {
        if (t->type == AST_ARRAY_TYPE) {
            return (t->child_count > 0 && t->children[0] && t->children[0]->type == AST_SUBRANGE &&
                    t->children[0]->left && t->children[0]->right) ? t : NULL;
        }
        if (t->type == AST_TYPE_DECL && t->left) { t = t->left; continue; }
        if (t->type == AST_TYPE_REFERENCE && t->right) { t = t->right; continue; }
        if ((t->type == AST_TYPE_REFERENCE || t->type == AST_TYPE_IDENTIFIER || t->type == AST_VARIABLE) &&
            t->token && t->token->value) {
            AST *n = lookupType(t->token->value);
            if (!n || n == t) return NULL;
            t = n;
            continue;
        }
        return NULL;
    }
    return NULL;
}

/* Low(A), High(A) and Length(A) of a static array, a variable's, a typed
 * constant's or an array type's, are constants: `array[0..High(Staff)]`.
 * They become the array's declared bounds. */
static void parserFoldStaticArrayBounds(Parser *parser, AST **slot) {
    AST *node = slot ? *slot : NULL;
    if (!node || astNoRoomFor(node)) return;
    if (node->type == AST_PROCEDURE_CALL && !node->left && node->token && node->token->value &&
        node->child_count == 1 && node->children[0] && node->children[0]->type == AST_VARIABLE &&
        node->children[0]->token && node->children[0]->token->value) {
        const char *fn = node->token->value;
        bool isLow = strcasecmp(fn, "low") == 0, isHigh = strcasecmp(fn, "high") == 0;
        bool isLength = strcasecmp(fn, "length") == 0;
        if (isLow || isHigh || isLength) {
            const char *name = node->children[0]->token->value;
            AST *decl = parserFindValueDecl(parser, name);
            AST *arr = decl ? resolveStaticArrayType(decl->right) : NULL;
            if (!decl && !arr) arr = resolveStaticArrayType(lookupType(name));
            if (arr) {
                AST *range = arr->children[0];
                AST *rep;
                if (isLength) {
                    AST *diff;
                    Token *minus = newToken(TOKEN_MINUS, "-", 0, 0);
                    Token *plus = newToken(TOKEN_PLUS, "+", 0, 0);
                    Token *one = newToken(TOKEN_INTEGER_CONST, "1", 0, 0);
                    diff = newASTNode(AST_BINARY_OP, minus);
                    setLeft(diff, copyAST(range->right));
                    setRight(diff, copyAST(range->left));
                    rep = newASTNode(AST_BINARY_OP, plus);
                    setLeft(rep, diff);
                    AST *oneNode = newASTNode(AST_NUMBER, one);
                    setTypeAST(oneNode, TYPE_INTEGER);
                    setRight(rep, oneNode);
                    setTypeAST(diff, TYPE_INTEGER);
                    setTypeAST(rep, TYPE_INTEGER);
                    freeToken(minus); freeToken(plus); freeToken(one);
                } else {
                    rep = copyAST(isLow ? range->left : range->right);
                }
                if (rep) {
                    rep->parent = node->parent;
                    freeAST(node);
                    *slot = rep;
                }
                return;
            }
        }
    }
    parserFoldStaticArrayBounds(parser, &node->left);
    parserFoldStaticArrayBounds(parser, &node->right);
    for (int i = 0; i < node->child_count; i++) parserFoldStaticArrayBounds(parser, &node->children[i]);
}

static AST *parserCurrentRoutineBlock(Parser *parser) {
    if (!parser || !parser->current_routine) {
        return NULL;
    }

    if (parser->current_routine->type == AST_PROCEDURE_DECL) {
        return parser->current_routine->right;
    }
    if (parser->current_routine->type == AST_FUNCTION_DECL) {
        return parser->current_routine->extra;
    }
    return NULL;
}

static AST *parserCurrentRoutineDeclarations(Parser *parser) {
    AST *blockNode = parserCurrentRoutineBlock(parser);
    if (!blockNode || blockNode->type != AST_BLOCK || blockNode->child_count <= 0) {
        return NULL;
    }

    AST *decls = blockNode->children[0];
    if (!decls || decls->type != AST_COMPOUND) {
        return NULL;
    }
    return decls;
}

/* `join` is PSCAL's thread-join statement, but Free Pascal programs name
 * routines Join. Once a routine of that name is declared, the word is that
 * routine's name for the rest of the program. */
static PSCAL_THREAD_LOCAL bool gJoinIsName = false;
/* A program that declares a routine named Spawn calls it by that name. */
static PSCAL_THREAD_LOCAL bool gSpawnIsName = false;
/* join and spawn are PSCAL words, not Free Pascal ones: in a routine's name
 * they are the program's own, and from then on every use of them is. */
static void routineNameKeyword(Parser *parser) {
    if (!parser || !parser->current_token) return;
    if (parser->current_token->type == TOKEN_JOIN) {
        parser->current_token->type = TOKEN_IDENTIFIER;
        gJoinIsName = true;
    } else if (parser->current_token->type == TOKEN_SPAWN) {
        parser->current_token->type = TOKEN_IDENTIFIER;
        gSpawnIsName = true;
    }
}

static bool tokenTypeIsIdentifierLike(TokenType type) {
    return type == TOKEN_IDENTIFIER || type == TOKEN_LABEL;
}

static bool tokenIsIdentifierLike(const Token *token) {
    return token && tokenTypeIsIdentifierLike(token->type);
}

static bool currentTokenIsIdentifierLike(Parser *parser) {
    return parser && tokenIsIdentifierLike(parser->current_token);
}

static bool tokenMatchesKeyword(const Token *token, const char *keyword) {
    return token && token->value && keyword && strcasecmp(pscalPlainName(token->value), keyword) == 0;
}

/* Default parameter values: a call to a declared routine that leaves trailing
 * arguments off gets copies of the declaration's default expressions, so the
 * compiler sees a full argument list. A call through a procedure pointer has
 * no declaration to read and takes every argument. */
static AST *controlledStatement(Parser *parser);

static void pascalApplyDefaultArguments(Parser *parser, AST *call) {
    if (!parser || !call || call->type != AST_PROCEDURE_CALL || !call->token || !call->token->value) {
        return;
    }
    Symbol *sym = NULL;
    if (call->left) {
        if (call->left->type != AST_VARIABLE || !call->left->token || !call->left->token->value) {
            return;
        }
        char qualified[512];
        snprintf(qualified, sizeof(qualified), "%s.%s", call->left->token->value, call->token->value);
        sym = lookupProcedure(qualified);
    } else {
        sym = lookupProcedure(call->token->value);
        if (!sym && parser->current_unit_name_context) {
            /* Inside a unit its own routines are entered as unit.name. */
            char qualified[512];
            snprintf(qualified, sizeof(qualified), "%s.%s",
                     parser->current_unit_name_context, call->token->value);
            sym = lookupProcedure(qualified);
        }
    }
    if (sym && sym->is_alias && sym->real_symbol) {
        sym = sym->real_symbol;
    }
    AST *decl = sym ? sym->type_def : NULL;
    if (!decl || (decl->type != AST_PROCEDURE_DECL && decl->type != AST_FUNCTION_DECL)) {
        return;
    }
    /* [a, b, c] for an open-array parameter (`array of T`) is an array
     * constructor, not a set. */
    for (int i = 0; i < call->child_count && i < decl->child_count; i++) {
        AST *arg = call->children[i];
        AST *param = decl->children[i];
        if (!arg || arg->type != AST_SET || !param || param->type != AST_VAR_DECL) continue;
        AST *ptype = param->right;
        /* `set of T` shares the ARRAY_TYPE node, marked TYPE_SET: its
         * argument stays a set. */
        if (!ptype || ptype->type != AST_ARRAY_TYPE || ptype->child_count != 0 ||
            ptype->var_type == TYPE_SET) continue;
        bool has_range = false;
        for (int k = 0; k < arg->child_count; k++) {
            if (arg->children[k] && arg->children[k]->type == AST_SUBRANGE) has_range = true;
        }
        if (has_range) continue;
        arg->type = AST_ARRAY_LITERAL;
        setTypeAST(arg, TYPE_ARRAY);
    }
    for (int i = call->child_count; i < decl->child_count; i++) {
        AST *param = decl->children[i];
        if (!param || param->type != AST_VAR_DECL || !param->left) {
            return; /* no default: the arity check reports the call */
        }
        AST *arg = copyAST(param->left);
        if (!arg) {
            return;
        }
        addChild(call, arg);
    }
}

static AST *labelDeclarationBlock(Parser *parser) {
    if (!parser) {
        return NULL;
    }

    eat(parser, TOKEN_LABEL);

    AST *list = newASTNode(AST_COMPOUND, NULL);
    if (!list) {
        return NULL;
    }

    bool saw_label = false;
    while (parser->current_token &&
           (tokenIsIdentifierLike(parser->current_token) ||
            parser->current_token->type == TOKEN_INTEGER_CONST)) {
        Token *label_copy = copyToken(parser->current_token);
        if (!label_copy && parser->current_token) {
            freeAST(list);
            pascalParseStop();
        }

        TokenType label_type = parser->current_token->type;
        eat(parser, label_type);

        AST *decl = newLabelDeclaration(label_copy);
        freeToken(label_copy);
        if (!decl) {
            freeAST(list);
            return NULL;
        }
        addChild(list, decl);
        saw_label = true;

        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else {
            break;
        }
    }

    if (!saw_label) {
        errorParser(parser, "Expected one or more labels after LABEL");
        freeAST(list);
        return NULL;
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
        errorParser(parser, "Expected ';' after label declaration");
        freeAST(list);
        return NULL;
    }

    eat(parser, TOKEN_SEMICOLON);
    return list;
}

/* FINALIZATION is a word only in a unit, where its last section can start. */
static bool startsFinalization(const Parser *parser, const Token *token) {
    return parser->current_unit_name_context && token && token->type == TOKEN_IDENTIFIER && token->value &&
           strcasecmp(token->value, "finalization") == 0;
}

static bool atFinalization(const Parser *parser) {
    return startsFinalization(parser, parser->current_token);
}

AST *declarations(Parser *parser, bool in_interface) {
    refuseDeepNesting(parser);
#ifdef DEBUG
    fprintf(stderr, "[DEBUG declarations] ENTER. Current token: %s ('%s')\n",
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
            (parser->current_token && parser->current_token->value) ? parser->current_token->value : "NULL_VALUE");
    fflush(stderr);
#endif
    AST *node = newASTNode(AST_COMPOUND, NULL);
    bool in_routine = parser->current_routine != NULL;
    if (in_routine) {
        int at = parser->open_scope_count++;
        if (at < (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) {
            parser->open_scopes[at].routine = parser->current_routine;
            parser->open_scopes[at].decls = node;
        }
    } else {
        parser->top_declarations[in_interface ? 0 : 1] = node;
    }

    while (1) {
#ifdef DEBUG
    fprintf(stderr, "[DEBUG declarations] Loop start. Current token: %s ('%s')\n",
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
            (parser->current_token && parser->current_token->value) ? parser->current_token->value : "NULL_VALUE");
    fflush(stderr);
#endif
        if (parser->current_token == NULL) {
            fprintf(stderr, "Parser error: Unexpected end of file in declarations block.\n");
            fflush(stderr); // Ensure message is printed
            // pascalParseStop(); // Or allow graceful exit if preferred
            break; // Exit the while(1) loop
        }

        if (parser->current_token->type == TOKEN_LABEL) {
            AST *labels = labelDeclarationBlock(parser);
            if (labels && labels->type != AST_NOOP) {
                addChild(node, labels);
            } else if (labels) {
                freeAST(labels);
            }
        } else if (parser->current_token->type == TOKEN_CONST) {
            eat(parser, TOKEN_CONST);
            // Loop for multiple constant declarations within a single CONST block
            while (currentTokenIsIdentifierLike(parser) && !atFinalization(parser)) {
                AST *constDecl = constDeclaration(parser); // Parses "identifier = value;"
                if (!constDecl || constDecl->type == AST_NOOP) {
                    // constDeclaration should call errorParser if there's a syntax error.
                    // Breaking here means we stop processing further consts in this block.
                    break;
                }
                addChild(node, constDecl);
            }
        } else if (parser->current_token->type == TOKEN_TYPE) {
#ifdef DEBUG
            fprintf(stderr, "[DEBUG declarations] Matched TOKEN_TYPE. About to eat.\n");
            fflush(stderr);
#endif
            eat(parser, TOKEN_TYPE);
#ifdef DEBUG
            fprintf(stderr, "[DEBUG declarations] Ate TOKEN_TYPE. Current token: %s ('%s')\n",
                    parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
                    (parser->current_token && parser->current_token->value) ? parser->current_token->value : "NULL_VALUE");
            fflush(stderr);
#endif
            // Loop for multiple type alias lines within a single TYPE block
            parser->in_type_section = true;
            while (currentTokenIsIdentifierLike(parser) && !atFinalization(parser)) {
                AST *typeDecl = typeDeclaration(parser); // Parses "TypeName = TypeSpecifier;"
                if (!typeDecl || typeDecl->type == AST_NOOP) {
                    // typeDeclaration should call errorParser on syntax error.
                    break;
                }
                addChild(node, typeDecl);
                // insertType() is called within typeDeclaration to register the type.
            }
            parser->in_type_section = false;
        } else if (parser->current_token->type == TOKEN_VAR) {
            eat(parser, TOKEN_VAR);
            // Loop for multiple variable declaration lines within a single VAR block
            // e.g., VAR a,b: integer; c: char;
            while (parser->current_token &&
                   parser->current_token->type == TOKEN_IDENTIFIER && !atFinalization(parser)) {
                AST *vdecl_result = varDeclaration(parser, parser->current_unit_name_context == NULL);
                if (!vdecl_result || vdecl_result->type == AST_NOOP) {
                    // varDeclaration should call errorParser on syntax error.
                    break;
                }

                if (vdecl_result->type == AST_COMPOUND) {
                    // Transfer children (individual AST_VAR_DECLs) from the compound node
                    for (int k = 0; k < vdecl_result->child_count; ++k) {
                        AST *individual_var_decl = vdecl_result->children[k];
                        if (individual_var_decl) {
                            addChild(node, individual_var_decl);
                        }
                    }
                    vdecl_result->children = NULL; // Prevent double free
                    vdecl_result->child_count = 0;
                    vdecl_result->child_capacity = 0;
                    freeAST(vdecl_result); // Free the AST_COMPOUND wrapper
                } else if (vdecl_result->type == AST_VAR_DECL) {
                    addChild(node, vdecl_result);
                }

                // After "var_id_list : type_spec", a semicolon is expected to either
                // separate it from the next var_id_list or terminate the VAR section
                // if followed by another keyword (CONST, TYPE, PROCEDURE, BEGIN, etc.)
                if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
                    eat(parser, TOKEN_SEMICOLON);
                    // If after the semicolon, the next token is not an identifier,
                    // this inner while loop for VARs will terminate.
                } else {
                    // If it's not a semicolon, and the next line *does* start with an identifier,
                    // it implies a missing semicolon between var declaration lines.
                    if (parser->current_token &&
                        parser->current_token->type == TOKEN_IDENTIFIER) {
                         errorParser(parser, "Expected semicolon to separate variable declarations within VAR block");
                    }
                    // If not a semicolon and not another identifier, this VAR section is ending.
                    // The inner `while` loop condition will handle termination.
                    break; // Break from this inner `while` loop for VAR lines.
                }
            }
        } else if (parser->current_token->type == TOKEN_PROCEDURE ||
                   parser->current_token->type == TOKEN_FUNCTION) {
            AST *decl_routine = (parser->current_token->type == TOKEN_PROCEDURE)
                        ? procedureDeclaration(parser, in_interface)
                        : functionDeclaration(parser, in_interface);
            if (!decl_routine || decl_routine->type == AST_NOOP) {
                // procedureDeclaration/functionDeclaration should handle their own errors.
                // Breaking here exits the outer while(1) loop.
                break;
            }
            addChild(node, decl_routine);
            // `addProcedure` is called from within procedureDeclaration/functionDeclaration.
            
            // A semicolon usually follows a procedure/function declaration (header or full).
            // `procedureDeclaration` (if not in_interface) eats the semicolon after the block's END.
            // This semicolon here would be for the one after a header in an interface,
            // or after a full declaration if not eaten internally.
            if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
                eat(parser, TOKEN_SEMICOLON);
            }
            // If `in_interface` and no semicolon, the block might be ending.
            // If not `in_interface`, `procedureDeclaration` should have eaten the final semicolon.
            // Further error checking for missing semicolons could be added if needed,
            // depending on how strictly the grammar is enforced here vs. letting the next
            // token check in the outer loop handle it.
        } else {
            // Token is not CONST, TYPE, VAR, PROCEDURE, or FUNCTION.
            // This signifies the end of the declarations section.
            break;
        }
    }
#ifdef DEBUG
    fprintf(stderr, "[DEBUG declarations] EXIT. Next token: %s ('%s')\n",
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
            (parser->current_token && parser->current_token->value) ? parser->current_token->value : "NULL_VALUE");
    fflush(stderr);
#endif
    if (in_routine) parser->open_scope_count--;
    return node;
}

/* What a name means.
 *
 * The compiler's tables are keyed by one name each, and what a unit declares would share them with the program and every
 * other unit. So the parser gives a name that would meet another file's one of its own, `total$ua`, where it is declared,
 * and turns every identifier into the name it stands for as the token is read (nameCurrentToken): first the routine's own
 * names, then this file's, then those in the interfaces of the units it uses, the last in the uses clause first. `ua.total`
 * becomes that one identifier, too. A `$` can't stand in a name in the source; pscalPlainName() takes it off again. */
typedef struct Name {
    const char *plain;     /* as in the source, in small letters; both are interned */
    const char *internal;
    bool exported;         /* a unit's interface declares it */
    bool is_enum;          /* an enumeration: TColor.Green is its Green */
    struct Name *next;
} Name;

enum { NAME_BUCKETS = 128 };

/* A unit is read in three steps. Between them it waits when a unit it uses isn't far enough. */
typedef enum { UNIT_STARTS, UNIT_HAS_USES, UNIT_HAS_INTERFACE, UNIT_IS_DONE } UnitStage; /* what it has by now */

/* The program, or a unit it uses. */
typedef struct PascalFile {
    const char *name;                /* in its first line */
    const char *used_as;             /* in the uses clause: a file unit.pas may hold another unit */
    const char *path;                /* of a unit's file, for messages */
    const char *text;                /* while it is being read */
    bool is_unit;
    Name *names[NAME_BUCKETS];
    struct PascalFile **uses;        /* the first counts least */
    int use_count, use_capacity;
    /* A unit only: */
    UnitStage stage;
    unsigned waits;                  /* its place among those that do, from 1 */
    bool linked;                     /* the interface, ahead of the rest */
    int depth;
    char *source;
    Lexer lexer;
    Parser parser;
    PascalSwitches switches;
    AST *unit;
    struct PascalFile *next;
} PascalFile;

static PSCAL_THREAD_LOCAL PascalFile *gFiles = NULL;        /* of this compilation, newest first */
static PSCAL_THREAD_LOCAL PascalFile *gFileBeingRead = NULL;

/* A name that counts in one routine only, and has one of its own in the tables. */
typedef struct {
    Parser *parser;
    int depth;
    Name name;
} LocalName;
static PSCAL_THREAD_LOCAL LocalName *gLocalNames = NULL;
static PSCAL_THREAD_LOCAL int gLocalNameCount = 0;
static PSCAL_THREAD_LOCAL int gLocalNameCapacity = 0;
static PSCAL_THREAD_LOCAL unsigned gLocalNameSerial = 0;

static unsigned nameBucket(const char *plain) {
    unsigned hash = 5381;
    for (const char *p = plain; *p; p++) hash = hash * 33 + (unsigned char)*p;
    return hash % NAME_BUCKETS;
}

static void *roomFor(size_t size) {
    void *room = calloc(1, size);
    if (!room) {
        fprintf(stderr, "Pascal parser: out of memory.\n");
        pascalParseStop();
    }
    return room;
}

static Name *findName(const PascalFile *file, const char *plain) {
    for (Name *name = file->names[nameBucket(plain)]; name; name = name->next) {
        if (strcmp(name->plain, plain) == 0) return name;
    }
    return NULL;
}

static Name *findLocalName(const Parser *parser, const char *plain) {
    for (int i = gLocalNameCount - 1; i >= 0; i--) {
        if (gLocalNames[i].parser == parser && strcmp(gLocalNames[i].name.plain, plain) == 0) return &gLocalNames[i].name;
    }
    return NULL;
}

/* What `plain` means at this place; NULL for a name nobody declares, such as a built-in routine's. */
static Name *nameHere(const Parser *parser, const char *plain) {
    Name *name = findLocalName(parser, plain);
    if (!name) name = findName(parser->file, plain);
    for (int i = parser->file->use_count - 1; !name && i >= 0; i--) {
        name = findName(parser->file->uses[i], plain);
        if (name && !name->exported) name = NULL;
    }
    return name;
}

static bool isFileCalled(const PascalFile *file, const char *plain) {
    return (file->name && strcmp(file->name, plain) == 0) || (file->used_as && strcmp(file->used_as, plain) == 0);
}

/* The unit that `plain` names in this file, which may be this file itself. */
static PascalFile *unitHere(PascalFile *file, const char *plain) {
    if (isFileCalled(file, plain)) return file;
    for (int i = file->use_count - 1; i >= 0; i--) {
        if (isFileCalled(file->uses[i], plain)) return file->uses[i];
    }
    return NULL;
}

/* Gives a token the name it goes by, and keeps the source's spelling. */
static void nameToken(Token *token, const char *internal) {
    if (strcmp(token->value, internal) == 0) return;
    if (!token->display) token->display = pscalPlainName(pscalInternName(token->value));
    char *value = strdup(internal);
    if (!value) pascalParseStop();
    free(token->value);
    token->value = value;
    token->length = strlen(value);
}

/* A field, a method and a directive go by the name in the source, whatever else has it. */
static void usePlainName(Token *token) {
    if (token && token->value && strchr(token->value, '$')) nameToken(token, pscalPlainName(token->value));
}

/* A name with nothing but blanks between it and a period. */
static bool periodFollows(const Lexer *lexer) {
    const char *p = lexer->text + lexer->pos;
    while (*p && isspace((unsigned char)*p)) p++;
    return *p == '.' && p[1] != '.' && p[1] != ')';
}

/* A routine around this place has a parameter, variable, constant or routine of this name. */
static bool isLocalHere(Parser *parser, const char *name) {
    AST *routine = parser->current_routine;
    if (routine) {
        AST *body = (routine->type == AST_PROCEDURE_DECL) ? routine->right : routine->extra;
        AST *decls = (body && body->type == AST_BLOCK && body->child_count > 0) ? body->children[0] : NULL;
        if (bindingInRoutine(routine, decls, name) != NAME_NOT_HERE) return true;
    }
    for (int i = parser->open_scope_count - 1; i >= 0; --i) {
        if (i >= (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) continue;
        if (bindingInRoutine(parser->open_scopes[i].routine, parser->open_scopes[i].decls, name) != NAME_NOT_HERE) return true;
    }
    return false;
}

/* Inside a function `Result`, and inside a method `Self`, is what Pascal says, whatever else is called that. */
static bool isRoutinesOwnWord(Parser *parser, const char *plain) {
    bool result = strcmp(plain, "result") == 0;
    if (!result && strcmp(plain, "self") != 0) return false;
    for (int i = parser->open_scope_count; i >= 0; --i) {
        if (i > (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) continue;
        AST *routine = i == 0 ? parser->current_routine : parser->open_scopes[i - 1].routine;
        if (!routine || !routine->token) continue;
        if (result ? routine->type == AST_FUNCTION_DECL : strchr(routine->token->value, '.') != NULL) return true;
    }
    return false;
}

/* The token becomes the name `spelled` with a period in it, as the source writes it. */
static void nameTokenQualified(Token *token, const Token *member, const char *internal) {
    char spelled[MAX_SYMBOL_LENGTH * 2 + 2];
    snprintf(spelled, sizeof(spelled), "%s.%s", token->display ? token->display : token->value,
             member->display ? member->display : member->value);
    token->display = pscalInternName(spelled);
    nameToken(token, internal);
}

/* `ua.total`: the current token is `ua`, and takes in the rest when that unit, or this file, has a `total`. Anything
 * else stays as it is, such as the name of a built-in routine. */
static Name *readQualifiedName(Parser *parser, Token *token) {
    PascalFile *unit = unitHere(parser->file, token->value);
    if (!unit || isLocalHere(parser, token->value)) return NULL;
    Lexer before = *parser->lexer;
    Token *period = getNextToken(parser->lexer);
    Token *member = period && period->type == TOKEN_PERIOD ? getNextToken(parser->lexer) : NULL;
    Name *name = NULL;
    if (member && member->value && (tokenIsIdentifierLike(member) || member->type == TOKEN_JOIN || member->type == TOKEN_SPAWN ||
                                    member->type == TOKEN_FORWARD)) {
        name = findName(unit, member->value);
    }
    if (name && !name->exported && unit != parser->file) name = NULL;
    if (name) nameTokenQualified(token, member, name->internal);
    else *parser->lexer = before;
    if (period) freeToken(period);
    if (member) freeToken(member);
    return name;
}

static AST *enumTypeOf(AST *type) {
    for (int guard = 0; type && guard < 16; guard++) {
        if (type->type == AST_ENUM_TYPE) return type;
        AST *next = type->type == AST_TYPE_DECL ? type->left : type->right;
        if (type->type != AST_TYPE_DECL && type->type != AST_TYPE_REFERENCE) return NULL;
        if (!next && type->token && type->token->value) next = lookupType(type->token->value);
        if (next == type) return NULL;
        type = next;
    }
    return NULL;
}

/* `TColor.Green`, the current token being an enumeration's name. */
static void readEnumMember(Parser *parser, Token *token) {
    AST *type = enumTypeOf(lookupType(token->value));
    if (!type || isLocalHere(parser, token->value)) return;
    Lexer before = *parser->lexer;
    Token *period = getNextToken(parser->lexer);
    Token *member = period && period->type == TOKEN_PERIOD ? getNextToken(parser->lexer) : NULL;
    const char *internal = NULL;
    for (int i = 0; member && member->value && i < type->child_count && !internal; i++) {
        const AST *value = type->children[i];
        if (value && value->token && strcmp(pscalPlainName(value->token->value), member->value) == 0) internal = value->token->value;
    }
    if (internal) nameTokenQualified(token, member, internal);
    else *parser->lexer = before;
    if (period) freeToken(period);
    if (member) freeToken(member);
}

/* The current token has just been read, behind one of type `before`. */
static void nameCurrentToken(Parser *parser, TokenType before) {
    Token *token = parser->current_token;
    if (!parser->file || !token || token->type != TOKEN_IDENTIFIER || !token->value) return;
    if (before == TOKEN_PERIOD) return; /* r.Total is a field */
    const char *plain = token->value;
    Name *name = findLocalName(parser, plain);
    if (!name && isRoutinesOwnWord(parser, plain)) return;
    if (!name) name = findName(parser->file, plain);
    if (!name && periodFollows(parser->lexer)) name = readQualifiedName(parser, token);
    if (!name) name = nameHere(parser, plain);
    if (!name) return;
    if (!token->display || !strchr(token->display, '.')) nameToken(token, name->internal);
    if (name->is_enum && periodFollows(parser->lexer)) readEnumMember(parser, token);
}

typedef enum { NAMES_VALUE, NAMES_TYPE } NameKind; /* a routine is a value here, an enumeration's member a type's part */

/* `token` declares a name in a routine. */
static void declareLocalName(Parser *parser, Token *token, NameKind kind) {
    const char *plain = pscalInternName(pscalPlainName(token->value));
    for (int i = gLocalNameCount - 1; i >= 0 && gLocalNames[i].parser == parser && gLocalNames[i].depth == parser->routine_depth; i--) {
        if (gLocalNames[i].name.plain == plain) { /* a forward routine's body, a type `^T` has announced */
            nameToken(token, gLocalNames[i].name.internal);
            return;
        }
    }
    /* A type is in a table that knows no routines, and what has the same name outside must not be taken for this one,
     * nor this one for `ua.name`. Any other keeps its name. */
    if (kind == NAMES_VALUE && !nameHere(parser, plain) && !lookupGlobalSymbol(plain)) return;
    if (gLocalNameCount == gLocalNameCapacity) {
        int capacity = gLocalNameCapacity ? gLocalNameCapacity * 2 : 64;
        LocalName *grown = realloc(gLocalNames, sizeof(LocalName) * (size_t)capacity);
        if (!grown) pascalParseStop();
        gLocalNames = grown;
        gLocalNameCapacity = capacity;
    }
    char internal[MAX_SYMBOL_LENGTH + 16];
    snprintf(internal, sizeof(internal), "%s$%u", plain, ++gLocalNameSerial);
    LocalName *local = &gLocalNames[gLocalNameCount++];
    memset(local, 0, sizeof(*local));
    local->parser = parser;
    local->depth = parser->routine_depth;
    local->name.plain = plain;
    local->name.internal = pscalInternName(internal);
    nameToken(token, local->name.internal);
}

static bool isNameTaken(const PascalFile *by, const char *plain) {
    /* What every program has from the start, as Output. And the VM knows crt's TextAttr by its name. */
    if (lookupGlobalSymbol(plain) || (strcmp(plain, "textattr") == 0 && !isFileCalled(by, "crt"))) return true;
    for (const PascalFile *file = gFiles; file; file = file->next) {
        const Name *name = file == by ? NULL : findName(file, plain);
        if (name && name->internal == name->plain) return true;
    }
    return false;
}

/* `token` declares a name: of the routine being read, or else of the file. */
static void declareName(Parser *parser, Token *token, NameKind kind) {
    if (!parser->file || !token || token->type != TOKEN_IDENTIFIER || !token->value) return;
    if (parser->routine_depth > 0) {
        declareLocalName(parser, token, kind);
        return;
    }
    PascalFile *file = parser->file;
    const char *plain = pscalInternName(pscalPlainName(token->value));
    Name *name = findName(file, plain);
    if (!name) {
        name = roomFor(sizeof(*name));
        name->plain = plain;
        name->internal = plain;
        name->exported = parser->in_interface;
        /* What a unit keeps to itself has a name of its own at once, so that no other file finds it. */
        if (isNameTaken(file, plain) || (file->is_unit && !name->exported)) {
            char internal[MAX_SYMBOL_LENGTH * 2 + 2];
            snprintf(internal, sizeof(internal), "%s$%s", plain, file->is_unit ? file->name : "program");
            name->internal = pscalInternName(internal);
        }
        unsigned bucket = nameBucket(plain);
        name->next = file->names[bucket];
        file->names[bucket] = name;
    }
    nameToken(token, name->internal);
}

/* The names a declaration gives its variables or parameters. */
static void declareNames(Parser *parser, AST *group) {
    for (int i = 0; group && i < group->child_count; i++) {
        if (group->children[i] && group->children[i]->type == AST_VARIABLE) declareName(parser, group->children[i]->token, NAMES_VALUE);
    }
}

/* A routine's header and body: what is declared in it ends with it. */
static void enterRoutine(Parser *parser) {
    parser->routine_depth++;
}

static void leaveRoutine(Parser *parser) {
    parser->routine_depth--;
    while (gLocalNameCount > 0 && gLocalNames[gLocalNameCount - 1].parser == parser &&
           gLocalNames[gLocalNameCount - 1].depth > parser->routine_depth) {
        gLocalNameCount--;
    }
}

/* Behind a blank, a comment or a string of the source. */
static const char *skipToWord(const char *p) {
    for (;;) {
        if (isspace((unsigned char)*p)) {
            p++;
        } else if (*p == '{') {
            while (*p && *p != '}') p++;
            if (*p) p++;
        } else if (*p == '(' && p[1] == '*') {
            p += 2;
            while (*p && !(*p == '*' && p[1] == ')')) p++;
            if (*p) p += 2;
        } else if (*p == '/' && p[1] == '/') {
            while (*p && *p != '\n') p++;
        } else if (*p == '\'') {
            p++;
            while (*p && *p != '\'' && *p != '\n') p++;
            if (*p) p++;
        } else {
            return p;
        }
    }
}

/* `PNode = ^TNode;`: whether the declarations from here on have a `TNode = ...`, up to the next routine or statement. */
static bool typeIsDeclaredLater(const Parser *parser, const char *plain) {
    const char *p = parser->lexer->text + parser->lexer->pos;
    int depth = parser->record_depth;
    int parens = 0;
    bool in_types = true;
    bool starts = false; /* a declaration may begin here */
    while (*(p = skipToWord(p))) {
        if (!isalpha((unsigned char)*p) && *p != '_') {
            if (*p == '(') parens++;
            else if (*p == ')' && parens > 0) parens--;
            else if (*p == ';' && depth == 0 && parens == 0) starts = true;
            p++;
            continue;
        }
        char word[MAX_SYMBOL_LENGTH];
        size_t length = 0;
        for (; isalnum((unsigned char)*p) || *p == '_'; p++) {
            if (length + 1 < sizeof(word)) word[length++] = (char)tolower((unsigned char)*p);
        }
        word[length] = '\0';
        if (strcmp(word, "end") == 0) {
            if (depth-- <= 0) return false;
        } else if (starts && (strcmp(word, "procedure") == 0 || strcmp(word, "function") == 0 || strcmp(word, "begin") == 0 ||
                              strcmp(word, "implementation") == 0)) {
            return false;
        } else if (starts && (strcmp(word, "var") == 0 || strcmp(word, "const") == 0 || strcmp(word, "label") == 0 ||
                              strcmp(word, "type") == 0)) {
            in_types = strcmp(word, "type") == 0;
            continue;
        } else if (strcmp(word, "record") == 0 || (!starts && strcmp(word, "interface") == 0)) {
            depth++;
        } else if (starts && in_types && strcmp(word, plain) == 0 && *skipToWord(p) == '=') {
            return true;
        }
        starts = false;
    }
    return false;
}

/* The T of `^T`, which may be declared after it. */
static void announceType(Parser *parser, Token *token) {
    if (!parser->file || !parser->in_type_section || !token || token->type != TOKEN_IDENTIFIER) return;
    if (token->display && strchr(token->display, '.')) return;
    const char *plain = pscalPlainName(token->value);
    const Name *known = parser->routine_depth > 0 ? NULL : findName(parser->file, plain);
    for (int i = gLocalNameCount - 1; !known && i >= 0 && gLocalNames[i].parser == parser &&
                                      gLocalNames[i].depth == parser->routine_depth; i--) {
        if (strcmp(gLocalNames[i].name.plain, plain) == 0) known = &gLocalNames[i].name;
    }
    if (!known && typeIsDeclaredLater(parser, plain)) declareName(parser, token, NAMES_TYPE);
}

static void noteEnumType(Parser *parser, const char *internal, AST *type) {
    Name *name = enumTypeOf(type) ? nameHere(parser, pscalPlainName(internal)) : NULL;
    if (name && strcmp(name->internal, internal) == 0) name->is_enum = true;
}

/* `unit` counts most among those this file uses. */
static void addUse(PascalFile *file, PascalFile *unit) {
    for (int i = 0; i < file->use_count; i++) {
        if (file->uses[i] != unit) continue;
        memmove(&file->uses[i], &file->uses[i + 1], sizeof(*file->uses) * (size_t)(file->use_count - i - 1));
        file->uses[file->use_count - 1] = unit;
        return;
    }
    if (file->use_count == file->use_capacity) {
        int capacity = file->use_capacity ? file->use_capacity * 2 : 8;
        PascalFile **grown = realloc(file->uses, sizeof(*grown) * (size_t)capacity);
        if (!grown) pascalParseStop();
        file->uses = grown;
        file->use_capacity = capacity;
    }
    file->uses[file->use_count++] = unit;
}

static PascalFile *newFile(const char *used_as) {
    PascalFile *file = roomFor(sizeof(*file));
    file->used_as = used_as ? pscalInternName(used_as) : NULL;
    file->next = gFiles;
    gFiles = file;
    return file;
}

/* The units' trees stay until the program is done with: what the compiler pools from a unit points into it, as an array
 * constant's element type or a typed nil pointer's base type. */
void pascalFreeUnitAsts(void) {
    while (gFiles) {
        PascalFile *file = gFiles;
        gFiles = file->next;
        for (int i = 0; i < NAME_BUCKETS; i++) {
            while (file->names[i]) {
                Name *name = file->names[i];
                file->names[i] = name->next;
                free(name);
            }
        }
        if (file->unit) freeAST(file->unit);
        free(file->uses);
        free(file->source);
        free(file);
    }
    gFileBeingRead = NULL;
    free(gLocalNames);
    gLocalNames = NULL;
    gLocalNameCount = gLocalNameCapacity = 0;
    gLocalNameSerial = 0;
}

void startParser(Parser *parser, Lexer *lexer, const char *text, List *dependency_paths) {
    memset(parser, 0, sizeof(*parser));
    initLexer(lexer, text);
    parser->lexer = lexer;
    parser->dependency_paths = dependency_paths;
    parser->prev_token_type = TOKEN_UNKNOWN;
    parser->current_token = getNextToken(lexer);
}

void eatInternal(Parser *parser, TokenType type) {
    if (parser->current_token == NULL) { // Should not happen if called correctly
        fprintf(stderr, "Parser error in eatInternal: current_token is NULL. Expected %s.\n", tokenTypeToString(type));
        fflush(stderr);
        pascalParseStop(); // This is a critical internal error
    }

    if (parser->current_token->type == type ||
        (type == TOKEN_IDENTIFIER && parser->current_token->type == TOKEN_LABEL)) {
        Token *tokenToFree = parser->current_token;
        parser->prev_token_type = tokenToFree->type;
        parser->prev_token_line = tokenToFree->line;
        parser->prev_token_column = tokenToFree->column;
        // Get the next token BEFORE freeing the current one
        parser->current_token = getNextToken(parser->lexer);
        if (gJoinIsName && parser->current_token && parser->current_token->type == TOKEN_JOIN) {
            parser->current_token->type = TOKEN_IDENTIFIER;
        }
        if (gSpawnIsName && parser->current_token && parser->current_token->type == TOKEN_SPAWN) {
            parser->current_token->type = TOKEN_IDENTIFIER;
        }
        /* forward is a directive, not a reserved word, in Free Pascal: after
         * anything but the semicolon that ends a routine's header it is a
         * name (function Forward, d.Forward, x := Forward); a statement that
         * starts with it is handled in statement(). */
        if (parser->current_token && parser->current_token->type == TOKEN_FORWARD &&
            tokenToFree->type != TOKEN_SEMICOLON) {
            parser->current_token->type = TOKEN_IDENTIFIER;
        }
        nameCurrentToken(parser, tokenToFree->type);
        if (tokenToFree) {
            freeToken(tokenToFree);
        }
    } else {
        char err[128];
        snprintf(err, sizeof(err), "Expected token %s, got %s",
                 tokenTypeToString(type), tokenTypeToString(parser->current_token->type));
        errorParserHere(parser, err); // errorParserHere should call EXIT_FAILURE_HANDLER
    }
}

// parse_write_argument: parses an expression optionally followed by formatting specifiers.
// The syntax is: <expression> [ : <fieldWidth> [ : <decimalPlaces> ] ]
AST *parseWriteArguments(Parser *parser) {
    AST *argList = newASTNode(AST_COMPOUND, NULL);
    // Check if arguments are present (standard Pascal requires parentheses)
    if (parser->current_token->type != TOKEN_LPAREN) {
        // No arguments provided or non-standard syntax used.
        // Return an empty list. Caller (write/writelnStatement) handles this.
        return argList; // Return empty compound node
    }

    eat(parser, TOKEN_LPAREN); // Consume '('

    if (parser->current_token->type != TOKEN_RPAREN) { // Check if list isn't empty
        while (1) {
            AST *arg = parseWriteArgument(parser); // Parses expr [: width [: prec]]
            addChild(argList, arg);
            if (parser->current_token->type == TOKEN_COMMA) {
                eat(parser, TOKEN_COMMA);
            } else {
                break; // Exit loop if no comma follows
            }
        }
    }
    eat(parser, TOKEN_RPAREN); // Consume ')'
    return argList;
}

static AST *parsePostfixSelectors(Parser *parser, AST *node) {
    if (!parser || !node) {
        return node;
    }

    while (parser->current_token &&
           (parser->current_token->type == TOKEN_PERIOD ||
            parser->current_token->type == TOKEN_LBRACKET ||
            parser->current_token->type == TOKEN_CARET)) {
        
        if (parser->current_token->type == TOKEN_PERIOD) {
            eat(parser, TOKEN_PERIOD); // Consume '.'
            Token *field_token_snapshot = parser->current_token;
            /* string.Join: a keyword is a member name after the dot. */
            if (field_token_snapshot && field_token_snapshot->type == TOKEN_JOIN) {
                field_token_snapshot->type = TOKEN_IDENTIFIER;
            }
            if (!tokenIsIdentifierLike(field_token_snapshot)) {
                errorParser(parser, "Expected field name after '.'");
                // 'node' is the AST built so far (the record variable); return it.
                return node;
            }
            // For AST_FIELD_ACCESS, the node's token is the field name itself.
            AST *fa_node = newASTNode(AST_FIELD_ACCESS, field_token_snapshot);
            eat(parser, field_token_snapshot->type); // Consume the field identifier-like token

            setLeft(fa_node, node); // The current 'node' (e.g., record variable) becomes the left child
            node = fa_node;         // The new field_access_node becomes the current 'node'

            /* mylib.GetPi: a unit's function called with no argument list. */
            AST *unitRef = fa_node->left;
            if (unitRef && unitRef->type == AST_VARIABLE && !unitRef->left && unitRef->token &&
                unitRef->token->value && fa_node->token && fa_node->token->value &&
                (!parser->current_token ||
                 (parser->current_token->type != TOKEN_LPAREN &&
                  parser->current_token->type != TOKEN_ASSIGN))) {
                char qualified[512];
                snprintf(qualified, sizeof(qualified), "%s.%s", unitRef->token->value, fa_node->token->value);
                Symbol *qs = lookupProcedure(qualified);
                if (qs && qs->is_alias && qs->real_symbol) qs = qs->real_symbol;
                if (qs && qs->type_def && qs->type_def->type == AST_FUNCTION_DECL) {
                    fa_node->type = AST_PROCEDURE_CALL;
                    pascalApplyDefaultArguments(parser, fa_node);
                    if (qs->type_def->right) setTypeAST(fa_node, qs->type_def->right->var_type);
                    else setTypeAST(fa_node, qs->type);
                }
            }

        } else if (parser->current_token->type == TOKEN_LBRACKET) {
            eat(parser, TOKEN_LBRACKET); // Consume '['
            // AST_ARRAY_ACCESS node typically doesn't have its own primary token,
            // the left child is the array, and children are indices.
            AST *aa_node = newASTNode(AST_ARRAY_ACCESS, NULL);
            setLeft(aa_node, node); // Current 'node' (array variable) is the left child

            // Parse index expressions (one or more, comma-separated)
            do {
                AST *index_expr = expression(parser);
                if (!index_expr || index_expr->type == AST_NOOP) {
                    errorParser(parser, "Invalid index expression in lvalue");
                    freeAST(aa_node); // Clean up partially formed AST_ARRAY_ACCESS node
                    return node;      // Return the AST formed before this failed array access
                }
                addChild(aa_node, index_expr); // Add this index expression as a child

                if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
                    eat(parser, TOKEN_COMMA); // Consume comma, look for next index
                } else {
                    break; // No more commas, so no more indices
                }
            } while (1);

            if (!parser->current_token || parser->current_token->type != TOKEN_RBRACKET) {
                errorParser(parser, "Expected ']' to close array indices in lvalue");
                freeAST(aa_node); // Clean up partially formed AST_ARRAY_ACCESS node
                return node;      // Return the AST formed before this failed array access
            }
            eat(parser, TOKEN_RBRACKET); // Consume ']'
            node = aa_node; // The array_access_node is now the current 'node'

        } else if (parser->current_token->type == TOKEN_CARET) {
            eat(parser, TOKEN_CARET); // Consume '^'
            AST *deref_node = newASTNode(AST_DEREFERENCE, NULL);
            setLeft(deref_node, node);
            // The type of the dereferenced expression will be set during type annotation.
            // For parsing, we just build the structure.
            node = deref_node; // The dereference_node is now the current 'node'
        }
    }
    return node;
}

/* Selectors and helper-method calls after a value that factor() otherwise
 * returns at once (True.ToString). */
static AST *parsePostfixHelperTail(Parser *parser, AST *node) {
    node = parsePostfixSelectors(parser, node);
    while (node && parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
           node->type == AST_FIELD_ACCESS && node->left) {
        node->type = AST_PROCEDURE_CALL;
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
            AST* args = exprList(parser);
            if (!args || args->type == AST_NOOP) { errorParser(parser, "Bad arg list"); return node; }
            if (args->type == AST_COMPOUND) {
                for (int i = 0; i < args->child_count; i++) {
                    if (args->children[i]) { args->children[i]->parent = NULL; addChild(node, args->children[i]); }
                    args->children[i] = NULL;
                }
                args->child_count = 0;
            }
            freeAST(args);
        }
        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) { errorParser(parser, "Expected ) after args"); return node; }
        eat(parser, TOKEN_RPAREN);
        node = parsePostfixSelectors(parser, node);
    }
    return node;
}

// lvalue: Parses variable.field[index] etc. Calls expression for index.
AST *lvalue(Parser *parser) {
    Token *ident_token_snapshot = parser->current_token; // Snapshot the first token

    if (!tokenIsIdentifierLike(ident_token_snapshot)) {
        errorParser(parser, "Expected identifier at start of lvalue");
        return newASTNode(AST_NOOP, NULL); // Return a NOOP node on error
    }

    // Create the base variable node.
    // newASTNode should make its own copy of the token if it needs to persist it.
    AST *node = newASTNode(AST_VARIABLE, ident_token_snapshot);
    eat(parser, ident_token_snapshot->type); // Consume the first identifier-like token

    return parsePostfixSelectors(parser, node); // Return the fully constructed lvalue AST
}
// parseArrayType: Calls expression for bounds
AST *parseArrayType(Parser *parser) {
    eat(parser, TOKEN_ARRAY);
    // Support open array parameters of the form "array of <type>" by
    // skipping bound parsing when no index list is provided.
    if (parser->current_token && parser->current_token->type == TOKEN_OF) {
        eat(parser, TOKEN_OF);
        if (parser->current_token && parser->current_token->type == TOKEN_CONST) {
            /* array of const: an open array of SysUtils' TVarRec, each
             * argument wrapped by the type pass. */
            AST *varRec = lookupType("tvarrec");
            if (!varRec) {
                errorParserHere(parser, "'array of const' needs TVarRec from SysUtils");
                return NULL;
            }
            Token *t = newToken(TOKEN_IDENTIFIER, "tvarrec", parser->current_token->line,
                                parser->current_token->column);
            eat(parser, TOKEN_CONST);
            AST *ref = newASTNode(AST_TYPE_REFERENCE, t);
            freeToken(t);
            setTypeAST(ref, varRec->var_type);
            ref->right = varRec;
            AST *node = newASTNode(AST_ARRAY_TYPE, NULL);
            setTypeAST(node, TYPE_ARRAY);
            setRight(node, ref);
            return node;
        }
        AST *elemType = typeSpecifier(parser, 1);
        if (!elemType || elemType->type == AST_NOOP) {
            errorParser(parser, "Invalid element type for array");
            return NULL;
        }
        AST *node = newASTNode(AST_ARRAY_TYPE, NULL);
        setTypeAST(node, TYPE_ARRAY);
        node->children = NULL;
        node->child_count = 0;
        node->child_capacity = 0;
        setRight(node, elemType);
        return node;
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_LBRACKET) {
        errorParser(parser, "Expected '[' after ARRAY"); // Corrected error message
        return NULL;
    }
    eat(parser, TOKEN_LBRACKET);

    AST *indexList = newASTNode(AST_COMPOUND, NULL); // To hold AST_SUBRANGE nodes

    while (1) {
        AST *lower_expr_node = expression(parser);
        if (!lower_expr_node || lower_expr_node->type == AST_NOOP) {
            errorParser(parser, "Invalid lower bound expression for array");
            freeAST(indexList);
            return NULL;
        }

        /* array[T] for an ordinal type T (an enumeration, a subrange type,
         * Boolean, Char, Byte...) is array[Low(T)..High(T)]. */
        if (parser->current_token &&
            (parser->current_token->type == TOKEN_RBRACKET || parser->current_token->type == TOKEN_COMMA) &&
            (lower_expr_node->type == AST_VARIABLE || lower_expr_node->type == AST_TYPE_REFERENCE ||
             lower_expr_node->type == AST_PROCEDURE_CALL) && lower_expr_node->token &&
            lower_expr_node->token->value && !lower_expr_node->left && lower_expr_node->child_count == 0) {
            const char *tname = lower_expr_node->token->value;
            AST *t = lookupType(tname);
            for (int guard = 0; t && guard < 16; guard++) {
                if (t->type == AST_TYPE_DECL && t->left) { t = t->left; continue; }
                if (t->type == AST_TYPE_REFERENCE && t->right) { t = t->right; continue; }
                if (t->type == AST_TYPE_REFERENCE && t->token && t->token->value) {
                    AST *n = lookupType(t->token->value);
                    if (!n || n == t) break;
                    t = n;
                    continue;
                }
                break;
            }
            AST *lo = NULL, *hi = NULL;
            if (t && t->type == AST_SUBRANGE && t->left && t->right) {
                lo = copyAST(t->left);
                hi = copyAST(t->right);
            } else if ((t && t->type == AST_ENUM_TYPE) ||
                       (!t && (strcasecmp(tname, "boolean") == 0 || strcasecmp(tname, "char") == 0 ||
                               strcasecmp(tname, "ansichar") == 0 || strcasecmp(tname, "byte") == 0 ||
                               strcasecmp(tname, "shortint") == 0 || strcasecmp(tname, "word") == 0 ||
                               strcasecmp(tname, "smallint") == 0))) {
                Token *lowTok = newToken(TOKEN_IDENTIFIER, "low", lower_expr_node->token->line,
                                         lower_expr_node->token->column);
                Token *highTok = newToken(TOKEN_IDENTIFIER, "high", lower_expr_node->token->line,
                                          lower_expr_node->token->column);
                lo = newASTNode(AST_PROCEDURE_CALL, lowTok);
                hi = newASTNode(AST_PROCEDURE_CALL, highTok);
                freeToken(lowTok);
                freeToken(highTok);
                addChild(lo, copyAST(lower_expr_node));
                addChild(hi, copyAST(lower_expr_node));
            }
            if (lo && hi) {
                Value lo_eval = evaluateCompileTimeValue(lo);
                Value hi_eval = evaluateCompileTimeValue(hi);
                VarType rt = TYPE_UNKNOWN;
                bool ok = validateSubrangeBounds(parser, &lo_eval, &hi_eval, &rt);
                freeValue(&lo_eval);
                freeValue(&hi_eval);
                freeAST(lower_expr_node);
                if (!ok) {
                    freeAST(lo);
                    freeAST(hi);
                    freeAST(indexList);
                    return NULL;
                }
                AST *range = newASTNode(AST_SUBRANGE, NULL);
                setLeft(range, lo);
                setRight(range, hi);
                setTypeAST(range, rt);
                addChild(indexList, range);
                if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
                    eat(parser, TOKEN_COMMA);
                    continue;
                }
                break;
            }
            if (lo) freeAST(lo);
            if (hi) freeAST(hi);
        }

        parserFoldStaticArrayBounds(parser, &lower_expr_node);
        Value lower_eval = evaluateCompileTimeValue(lower_expr_node);
        VarType resolvedType = TYPE_UNKNOWN;

        if (!parser->current_token || parser->current_token->type != TOKEN_DOTDOT) {
            errorParser(parser, "Expected '..' in array range");
            freeValue(&lower_eval);
            freeAST(lower_expr_node);
            freeAST(indexList);
            return NULL;
        }
        eat(parser, TOKEN_DOTDOT);

        AST *upper_expr_node = expression(parser);
        if (!upper_expr_node || upper_expr_node->type == AST_NOOP) {
            errorParser(parser, "Invalid upper bound expression for array");
            freeValue(&lower_eval);
            freeAST(lower_expr_node);
            freeAST(indexList);
            return NULL;
        }

        parserFoldStaticArrayBounds(parser, &upper_expr_node);
        Value upper_eval = evaluateCompileTimeValue(upper_expr_node);

        bool ok = validateSubrangeBounds(parser, &lower_eval, &upper_eval, &resolvedType);
        // The VM keeps array bounds as 32-bit ints; `array[1..4294967297]`
        // used to become [1..1] without a word.
        if (ok && isIntegerFamilyType(lower_eval.type) && isIntegerFamilyType(upper_eval.type) &&
            (coerceToI64(&lower_eval, NULL, "array lower bound") < INT32_MIN ||
             coerceToI64(&upper_eval, NULL, "array upper bound") > INT32_MAX)) {
            errorParser(parser, "Array bounds must lie within -2147483648..2147483647");
            ok = false;
        }
        freeValue(&lower_eval);
        freeValue(&upper_eval);
        if (!ok) {
            freeAST(lower_expr_node);
            freeAST(upper_expr_node);
            freeAST(indexList);
            return NULL;
        }

        AST *range = newASTNode(AST_SUBRANGE, NULL);
        setLeft(range, lower_expr_node);
        setRight(range, upper_expr_node);
        setTypeAST(range, resolvedType);

        addChild(indexList, range);

        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else {
            break;
        }
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_RBRACKET) {
        errorParser(parser, "Expected ']' to close array dimension(s)");
        freeAST(indexList); // indexList contains AST_SUBRANGE nodes whose children (AST_NUMBER) will be freed
        return NULL;
    }
    eat(parser, TOKEN_RBRACKET);

    if (!parser->current_token || parser->current_token->type != TOKEN_OF) {
        errorParser(parser, "Expected 'OF' after array dimensions");
        freeAST(indexList);
        return NULL;
    }
    eat(parser, TOKEN_OF);

    AST *elemType = typeSpecifier(parser, 1); // allowAnonymous = true for element type
    if (!elemType || elemType->type == AST_NOOP) {
        errorParser(parser, "Invalid element type for array");
        freeAST(indexList);
        return NULL;
    }

    AST *node = newASTNode(AST_ARRAY_TYPE, NULL);
    setTypeAST(node, TYPE_ARRAY); // The node itself is of TYPE_ARRAY

    // Transfer children (the AST_SUBRANGE nodes with resolved AST_NUMBER bounds)
    if (indexList->child_count > 0) {
        node->children = indexList->children;
        node->child_count = indexList->child_count;
        node->child_capacity = indexList->child_capacity;
        astTakeDepth(node, indexList);
        for (int i = 0; i < node->child_count; ++i) {
            if (node->children[i]) {
                node->children[i]->parent = node;
            }
        }
        indexList->children = NULL; // Nullify to prevent double free
        indexList->child_count = 0;
        indexList->child_capacity = 0;
    } else {
        node->children = NULL;
        node->child_count = 0;
        node->child_capacity = 0;
    }
    freeAST(indexList); // Free the temporary AST_COMPOUND wrapper struct (not its children)

    setRight(node, elemType); // Link to the element type AST

    return node;
}

static void adoptRoutineParameters(AST *routine, AST *params) {
    if (!routine || !params) {
        return;
    }

    if (params->type == AST_COMPOUND && params->child_count > 0) {
        routine->children = params->children;
        routine->child_count = params->child_count;
        routine->child_capacity = params->child_capacity;
        astTakeDepth(routine, params);
        for (int i = 0; i < routine->child_count; i++) {
            if (routine->children[i]) {
                routine->children[i]->parent = routine;
            }
        }
        params->children = NULL;
        params->child_count = 0;
        params->child_capacity = 0;
    }

    freeAST(params);
}

static Token *parseQualifiedRoutineName(Parser *parser, const char *missingNameError) {
    if (!parser) {
        return NULL;
    }
    routineNameKeyword(parser);

    if (!currentTokenIsIdentifierLike(parser)) {
        if (missingNameError) {
            errorParser(parser, missingNameError);
        }
        return NULL;
    }

    Token *qualified = copyToken(parser->current_token);
    if (!qualified) {
        pascalParseStop();
    }

    size_t currentLen = qualified->value ? strlen(qualified->value) : 0;
    TokenType partType = parser->current_token->type;
    eat(parser, partType);

    while (parser->current_token && parser->current_token->type == TOKEN_PERIOD) {
        eat(parser, TOKEN_PERIOD);

        if (!currentTokenIsIdentifierLike(parser)) {
            freeToken(qualified);
            errorParser(parser, "Expected identifier after '.' in routine name");
            return NULL;
        }

        const char *segment = parser->current_token->value ? parser->current_token->value : "";
        size_t segmentLen = strlen(segment);
        size_t newLen = currentLen + 1 + segmentLen;

        char *newValue = realloc(qualified->value, newLen + 1);
        if (!newValue) {
            freeToken(qualified);
            pascalParseStop();
        }

        newValue[currentLen] = '.';
        memcpy(newValue + currentLen + 1, segment, segmentLen + 1);
        qualified->value = newValue;
        qualified->length = newLen;
        currentLen = newLen;

        partType = parser->current_token->type;
        eat(parser, partType);
    }

    if (!strchr(qualified->value, '.')) declareName(parser, qualified, NAMES_VALUE);
    return qualified;
}

static AST *parseInterfaceMethod(Parser *parser, bool isFunction) {
    TokenType keyword = isFunction ? TOKEN_FUNCTION : TOKEN_PROCEDURE;
    eat(parser, keyword);
    routineNameKeyword(parser);

    if (!currentTokenIsIdentifierLike(parser)) {
        errorParser(parser, isFunction ? "Expected function name after FUNCTION" :
                                         "Expected procedure name after PROCEDURE");
        return NULL;
    }

    Token *originalName = parser->current_token;
    Token *copiedName = copyToken(originalName);
    if (!copiedName) {
        pascalParseStop();
    }

    eat(parser, originalName->type);

    AST *routine = newASTNode(isFunction ? AST_FUNCTION_DECL : AST_PROCEDURE_DECL, copiedName);
    routine->is_forward_decl = true;
    usePlainName(routine->token);
    freeToken(copiedName);

    enterRoutine(parser);
    AST *params = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
            params = paramList(parser);
            if (!params) {
                freeAST(routine);
                return NULL;
            }
        }

        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
            errorParser(parser, "Expected ')' after parameter list");
            freeAST(params);
            freeAST(routine);
            return NULL;
        }
        eat(parser, TOKEN_RPAREN);
    }

    adoptRoutineParameters(routine, params);

    if (isFunction) {
        if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
            errorParser(parser, "Expected ':' before function return type");
            freeAST(routine);
            return NULL;
        }
        eat(parser, TOKEN_COLON);
        AST *returnType = typeSpecifier(parser, 0);
        if (!returnType) {
            freeAST(routine);
            return NULL;
        }
        setRight(routine, returnType);
        routine->var_type = returnType->var_type;
    } else {
        setTypeAST(routine, TYPE_VOID);
    }
    leaveRoutine(parser);

    if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
        errorParser(parser, "Expected ';' after routine declaration");
        freeAST(routine);
        return NULL;
    }
    eat(parser, TOKEN_SEMICOLON);

    while (parser->current_token) {
        TokenType t = parser->current_token->type;
        if (t == TOKEN_IDENTIFIER) {
            if (tokenMatchesKeyword(parser->current_token, "virtual")) {
                routine->is_virtual = true;
            } else {
                break;
            }
            eat(parser, TOKEN_IDENTIFIER);
        } else if (t == TOKEN_INLINE) {
            routine->is_inline = true;
            eat(parser, TOKEN_INLINE);
        } else {
            break;
        }

        if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
        } else {
            break;
        }
    }

    return routine;
}

static AST *parseRecordFieldDecl(Parser *parser) {
    AST *fieldDecl = newASTNode(AST_VAR_DECL, NULL);
    if (!fieldDecl) {
        pascalParseStop();
    }

    while (1) {
        if (!currentTokenIsIdentifierLike(parser)) {
            errorParser(parser, "Expected field identifier");
            freeAST(fieldDecl);
            return NULL;
        }

        AST *varNode = newASTNode(AST_VARIABLE, parser->current_token);
        usePlainName(varNode->token);
        eat(parser, parser->current_token->type);
        addChild(fieldDecl, varNode);

        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else {
            break;
        }
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
        errorParser(parser, "Expected :");
        freeAST(fieldDecl);
        return NULL;
    }
    eat(parser, TOKEN_COLON);

    AST *fieldType = typeSpecifier(parser, 1);
    if (!fieldType || fieldType->type == AST_NOOP) {
        errorParser(parser, "Bad field type");
        freeAST(fieldDecl);
        return NULL;
    }

    setTypeAST(fieldDecl, fieldType->var_type);
    setRight(fieldDecl, fieldType);
    return fieldDecl;
}

static AST *parseRecordEmbeddedBase(Parser *parser, AST *recordNode) {
    if (!parser || !recordNode || !parser->current_token || !parser->current_token->value) {
        return NULL;
    }

    if (!tokenMatchesKeyword(parser->current_token, "inherit")) {
        return NULL;
    }

    eat(parser, parser->current_token->type);

    if (recordNode->extra) {
        errorParser(parser, "Record may only embed one base record with inherit");
        return NULL;
    }

    AST *baseType = typeSpecifier(parser, 0);
    if (!baseType) {
        return NULL;
    }

    setExtra(recordNode, baseType);
    return baseType;
}

static void assignRecordFieldSlots(AST *fieldDecl, int baseSlot) {
    if (!fieldDecl || fieldDecl->type != AST_VAR_DECL) {
        return;
    }

    for (int i = 0; i < fieldDecl->child_count; i++) {
        AST *varNode = fieldDecl->children[i];
        if (varNode) {
            varNode->i_val = baseSlot + i;
        }
    }
}

/* Variant parts are numbered within their record (for Free Pascal's
 * SizeOf, which lays each arm from the same aligned offset): the field
 * groups of arm A of part P get i_val = P << 16 | A. */
static void tagVariantArmFields(AST *recordNode, int firstChild, int section, int arm) {
    for (int i = firstChild; recordNode && i < recordNode->child_count; i++) {
        AST *decl = recordNode->children[i];
        if (decl && decl->type == AST_VAR_DECL && decl->i_val == 0) {
            decl->i_val = (int)(((unsigned)section << 16) | ((unsigned)arm & 0xFFFFu));
        }
    }
}

/* Variant part numbers: unique across a run, so a part nested in another's
 * arm (numbered first, as it is parsed first) never shares its number. */
static PSCAL_THREAD_LOCAL unsigned gVariantSectionCounter = 0;

static int nextVariantSection(void) {
    gVariantSectionCounter = (gVariantSectionCounter % 0xFFFFu) + 1u;
    return (int)gVariantSectionCounter;
}

static bool parseVariantRecordSection(Parser *parser, AST *recordNode, int *slotCursor) {
    int variantBaseSlot = slotCursor ? *slotCursor : 0;
    int maxVariantSlot = variantBaseSlot;
    int variantSection = nextVariantSection();
    int variantArm = 0;

    eat(parser, TOKEN_CASE);

    if (currentTokenIsIdentifierLike(parser)) {
        Token *lookahead = peekToken(parser);
        bool has_discriminant = lookahead && lookahead->type == TOKEN_COLON;
        if (lookahead) {
            freeToken(lookahead);
        }

        if (has_discriminant) {
            AST *tagDecl = parseRecordFieldDecl(parser);
            if (!tagDecl) {
                return false;
            }
            assignRecordFieldSlots(tagDecl, variantBaseSlot);
            addChild(recordNode, tagDecl);
            variantBaseSlot += tagDecl->child_count;
            maxVariantSlot = variantBaseSlot;
            if (slotCursor) {
                *slotCursor = variantBaseSlot;
            }
        }
    }

    if (parser->current_token && parser->current_token->type != TOKEN_OF) {
        AST *variantType = typeSpecifier(parser, 1);
        if (!variantType || variantType->type == AST_NOOP) {
            errorParser(parser, "Expected discriminant type in variant record");
            if (variantType) {
                freeAST(variantType);
            }
            return false;
        }
        freeAST(variantType);
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_OF) {
        errorParser(parser, "Expected OF in variant record");
        return false;
    }
    eat(parser, TOKEN_OF);

    while (parser->current_token &&
           parser->current_token->type != TOKEN_END &&
           parser->current_token->type != TOKEN_RPAREN) {
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }

        AST *labelExpr = expression(parser);
        if (!labelExpr) {
            errorParser(parser, "Expected variant label");
            return false;
        }
        freeAST(labelExpr);

        while (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
            labelExpr = expression(parser);
            if (!labelExpr) {
                errorParser(parser, "Expected variant label after ','");
                return false;
            }
            freeAST(labelExpr);
        }

        if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
            errorParser(parser, "Expected ':' after variant label");
            return false;
        }
        eat(parser, TOKEN_COLON);

        if (!parser->current_token || parser->current_token->type != TOKEN_LPAREN) {
            errorParser(parser, "Expected '(' to open variant fields");
            return false;
        }
        eat(parser, TOKEN_LPAREN);

        int armSlotCursor = variantBaseSlot;
        int armFirstChild = recordNode->child_count;
        if (!parseRecordMembers(parser, recordNode, TOKEN_RPAREN, &armSlotCursor)) {
            return false;
        }
        tagVariantArmFields(recordNode, armFirstChild, variantSection, ++variantArm);
        if (armSlotCursor > maxVariantSlot) {
            maxVariantSlot = armSlotCursor;
        }

        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
            errorParser(parser, "Expected ')' to close variant fields");
            return false;
        }
        eat(parser, TOKEN_RPAREN);

        if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
        }
    }

    if (slotCursor) {
        *slotCursor = maxVariantSlot;
    }

    return true;
}

/* A field and a method, or two fields, of one name: Free Pascal's
 * "Duplicate identifier". A method named like a field used to hide it, so
 * the field could not be read (ops and function Ops). */
static void recordDuplicateMembers(AST *rec) {
    const char *names[256];
    int lines[256];
    int count = 0;
    for (int i = 0; rec && i < rec->child_count; i++) {
        AST *m = rec->children[i];
        if (!m) continue;
        AST *one[1];
        AST **items = NULL;
        int n = 0;
        if (m->type == AST_VAR_DECL) { items = m->children; n = m->child_count; }
        else if ((m->type == AST_PROCEDURE_DECL || m->type == AST_FUNCTION_DECL) && m->token) { one[0] = m; items = one; n = 1; }
        for (int j = 0; j < n; j++) {
            AST *v = items[j];
            if (!v || !v->token || !v->token->value) continue;
            const char *name = v->token->value;
            for (int k = 0; k < count; k++) {
                if (strcasecmp(names[k], name) == 0) {
                    fprintf(stderr, "%s: Duplicate identifier '%s' in a record: L%d already declares a field or "
                                    "method of that name (names do not differ by case).\n",
                            pscalLineName(v->token->line), pscalPlainName(name), lines[k]);
                    pascal_parser_error_count++;
                    return;
                }
            }
            if (count < 256) { names[count] = name; lines[count] = v->token->line; count++; }
        }
    }
}

static bool parseRecordMembers(Parser *parser, AST *recordNode, TokenType terminator, int *slotCursor) {
    refuseDeepNesting(parser);
    while (parser->current_token && parser->current_token->type != terminator) {
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }

        if (parser->current_token->type == TOKEN_PROCEDURE ||
            parser->current_token->type == TOKEN_FUNCTION) {
            bool isFunction = parser->current_token->type == TOKEN_FUNCTION;
            AST *method = parseInterfaceMethod(parser, isFunction);
            if (!method) {
                return false;
            }
            addChild(recordNode, method);
            continue;
        }

        if (parser->current_token->type == TOKEN_CASE) {
            if (!parseVariantRecordSection(parser, recordNode, slotCursor)) {
                return false;
            }
            continue;
        }

        if (tokenMatchesKeyword(parser->current_token, "inherit")) {
            Token *lookahead = peekToken(parser);
            bool hasEmbeddedBase = lookahead &&
                                   lookahead->type != TOKEN_COLON &&
                                   lookahead->type != TOKEN_COMMA;
            if (lookahead) {
                freeToken(lookahead);
            }

            if (hasEmbeddedBase) {
                AST *baseType = parseRecordEmbeddedBase(parser, recordNode);
                if (!baseType) {
                    return false;
                }
                if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
                    eat(parser, TOKEN_SEMICOLON);
                    continue;
                }
                errorParser(parser, "Expected ';' after record inherit declaration");
                return false;
            }
        }

        if (currentTokenIsIdentifierLike(parser)) {
            AST *fieldDecl = parseRecordFieldDecl(parser);
            if (!fieldDecl) {
                return false;
            }
            if (slotCursor) {
                assignRecordFieldSlots(fieldDecl, *slotCursor);
                *slotCursor += fieldDecl->child_count;
            }
            addChild(recordNode, fieldDecl);
            if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
                eat(parser, TOKEN_SEMICOLON);
            }
            continue;
        }

        errorParser(parser, "Expected field or method declaration in record");
        return false;
    }

    return true;
}

static void registerRecordMethodPrototype(Parser *parser, const char *recordName, AST *method) {
    if (!parser || !recordName || !method || !method->token || !method->token->value) {
        return;
    }

    if (!current_procedure_table) {
        return;
    }

    AST *methodCopy = copyAST(method);
    if (!methodCopy) {
        pascalParseStop();
    }

    methodCopy->is_forward_decl = true;

    if (methodCopy->token && methodCopy->token->value) {
        size_t recordLen = strlen(recordName);
        size_t methodLen = strlen(methodCopy->token->value);
        size_t qualifiedLen = recordLen + 1 + methodLen;
        char *qualifiedName = malloc(qualifiedLen + 1);
        if (!qualifiedName) {
            freeAST(methodCopy);
            pascalParseStop();
        }

        memcpy(qualifiedName, recordName, recordLen);
        qualifiedName[recordLen] = '.';
        memcpy(qualifiedName + recordLen + 1, methodCopy->token->value, methodLen + 1);

        free(methodCopy->token->value);
        methodCopy->token->value = qualifiedName;
        methodCopy->token->length = qualifiedLen;
    }

    addProcedure(parser, methodCopy, NULL, current_procedure_table);
    freeAST(methodCopy);
}

static void registerRecordMethods(Parser *parser, const char *recordName, AST *recordType) {
    if (!parser || !recordName || !recordType || recordType->type != AST_RECORD_TYPE) {
        return;
    }

    for (int i = 0; i < recordType->child_count; i++) {
        AST *child = recordType->children[i];
        if (!child) {
            continue;
        }
        if (child->type == AST_PROCEDURE_DECL || child->type == AST_FUNCTION_DECL) {
            registerRecordMethodPrototype(parser, recordName, child);
        }
    }
}

static AST *parseInterfaceType(Parser *parser) {
    AST *node = newASTNode(AST_INTERFACE, parser->current_token);
    eat(parser, TOKEN_INTERFACE);
    setTypeAST(node, TYPE_INTERFACE);

    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
        eat(parser, TOKEN_LPAREN);
        AST *baseList = newASTNode(AST_LIST, NULL);
        while (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
            AST *baseType = typeSpecifier(parser, 0);
            if (!baseType) {
                freeAST(baseList);
                freeAST(node);
                return NULL;
            }
            addChild(baseList, baseType);
            if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
                eat(parser, TOKEN_COMMA);
            } else {
                break;
            }
        }
        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
            errorParser(parser, "Expected ')' after interface ancestor list");
            freeAST(baseList);
            freeAST(node);
            return NULL;
        }
        eat(parser, TOKEN_RPAREN);
        if (baseList->child_count > 0) {
            setExtra(node, baseList);
        } else {
            freeAST(baseList);
        }
    }

    while (parser->current_token && parser->current_token->type == TOKEN_LBRACKET) {
        eat(parser, TOKEN_LBRACKET);
        while (parser->current_token && parser->current_token->type != TOKEN_RBRACKET) {
            AST *attr = expression(parser);
            if (attr) {
                freeAST(attr);
            }
            if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
                eat(parser, TOKEN_COMMA);
            } else {
                break;
            }
        }
        if (!parser->current_token || parser->current_token->type != TOKEN_RBRACKET) {
            errorParser(parser, "Expected ']' after interface attribute block");
            freeAST(node);
            return NULL;
        }
        eat(parser, TOKEN_RBRACKET);
    }

    while (parser->current_token && parser->current_token->type != TOKEN_END) {
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }

        if (parser->current_token->type == TOKEN_PROCEDURE ||
            parser->current_token->type == TOKEN_FUNCTION) {
            bool isFunction = parser->current_token->type == TOKEN_FUNCTION;
            AST *method = parseInterfaceMethod(parser, isFunction);
            if (!method) {
                freeAST(node);
                return NULL;
            }
            method->is_virtual = true;
            addChild(node, method);
            continue;
        }

        errorParser(parser, "Expected method declaration in interface type");
        freeAST(node);
        return NULL;
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_END) {
        errorParser(parser, "Expected END to close interface type");
        freeAST(node);
        return NULL;
    }
    eat(parser, TOKEN_END);

    return node;
}
/* Before a program is read. An earlier one on this thread that ended with an error left its files; nothing points into
 * them now. */
static void startCompilation(Parser *program) {
    pascalFreeUnitAsts();
    pascalForgetAbsoluteVariables();
    gToldOfMissingUnits = false;
    gPascalUsesSysUtils = false;
    program->file = newFile(NULL);
    program->file->text = program->lexer->text;
    gFileBeingRead = program->file;
}

/* The unit `unit` can't be read before the interface of `other` has been: it uses it there, or uses a unit there that does. */
static bool interfaceNeeds(PascalFile *unit, const PascalFile *other, int steps) {
    if (unit == other) return true;
    if (unit->stage >= UNIT_HAS_INTERFACE || steps > MAX_UNIT_DEPTH) return false;
    for (int i = 0; i < unit->use_count; i++) {
        if (interfaceNeeds(unit->uses[i], other, steps + 1)) return true;
    }
    return false;
}

/* `unit` can't be read on: one it uses has no interface yet or, once its own interface is there, waits for one that
 * hasn't. */
static bool isUnitBlocked(const PascalFile *unit, int steps) {
    for (int i = 0; i < unit->use_count; i++) {
        const PascalFile *used = unit->uses[i];
        if (used->stage < UNIT_HAS_INTERFACE) return true;
        if (unit->stage >= UNIT_HAS_INTERFACE && used->waits && steps < MAX_UNIT_DEPTH && isUnitBlocked(used, steps + 1)) return true;
    }
    return false;
}

static bool usesWaitingUnit(const PascalFile *unit) {
    for (int i = 0; unit->stage >= UNIT_HAS_INTERFACE && i < unit->use_count; i++) {
        if (unit->uses[i]->waits) return true;
    }
    return false;
}

static void readUnit(PascalFile *unit, BytecodeChunk *chunk);

/* An interface is there: the units that waited for it go on, in the order in which they began to wait. One that uses
 * another of them comes after it, so that the variables and statements of both run in that order. */
static void continueWaitingUnits(BytecodeChunk *chunk) {
    for (;;) {
        PascalFile *next = NULL;
        bool next_uses_waiting = false;
        for (PascalFile *file = gFiles; file; file = file->next) {
            if (!file->waits || isUnitBlocked(file, 0)) continue;
            bool uses_waiting = usesWaitingUnit(file);
            if (next && (uses_waiting != next_uses_waiting ? uses_waiting : file->waits > next->waits)) continue;
            next = file;
            next_uses_waiting = uses_waiting;
        }
        if (!next) return;
        next->waits = 0;
        readUnit(next, chunk);
    }
}

static void unitWaits(PascalFile *unit) {
    unsigned last = 0;
    for (const PascalFile *file = gFiles; file; file = file->next) {
        if (file->waits > last) last = file->waits;
    }
    unit->waits = last + 1;
}

/* PSCAL's units with something the compiler itself calls: they come first, so that no other unit has their names. */
static bool isCompilersUnit(const char *name) {
    return strcasecmp(name, "sysutils") == 0 || strcasecmp(name, "classes") == 0 || strcasecmp(name, "typinfo") == 0;
}

/* A unit without a file. Much of what a Free Pascal program takes from its units is built in, so this is no error. */
static void reportMissingUnit(const char *unit_name) {
    /* What every program has, Free Pascal's choices of thread, memory and string manager, and Crt's name on a Mac. */
    static const char *const kBuiltIn[] = { "system", "cthreads", "cmem", "cwstring", "crtmac" };
    char *own_units = findUnitFile("sysutils");
    if (!own_units) {
        if (gToldOfMissingUnits) return;
        gToldOfMissingUnits = true;
        char *folders = pascalUnitFolders(unit_name);
        fprintf(stderr, "Warning: unit '%s' not found, nor any other of PSCAL's own units. Looked in:\n%s"
                        "  Set PASCAL_LIB_DIR to the folder that has them.\n", unit_name, folders ? folders : "");
        free(folders);
        return;
    }
    free(own_units);
    for (size_t i = 0; i < sizeof(kBuiltIn) / sizeof(kBuiltIn[0]); i++) {
        if (strcasecmp(unit_name, kBuiltIn[i]) == 0) return;
    }
    fprintf(stderr, "Warning: unit '%s' not found; skipped (its routines may be built in).\n", unit_name);
}

/* Reads, compiles and links a unit that this file uses, or as much of it as can be now. */
static void loadUnit(Parser *user, const char *unit_name, bool implicit, BytecodeChunk *chunk) {
    PascalFile *file = user->file;
    char name[MAX_SYMBOL_LENGTH];
    snprintf(name, sizeof(name), "%s", unit_name);
    toLowerString(name);
    if (!implicit && strcmp(name, "sysutils") == 0) gPascalUsesSysUtils = true;

    PascalFile *unit = NULL;
    for (PascalFile *known = gFiles; known && !unit; known = known->next) {
        if (known->is_unit && strcmp(known->used_as, name) == 0) unit = known;
    }
    if (unit == file) return;
    if (unit) {
        if (file->is_unit && file->stage < UNIT_HAS_INTERFACE && interfaceNeeds(unit, file, 0)) {
            char message[MAX_SYMBOL_LENGTH * 2 + 160];
            snprintf(message, sizeof(message),
                     "the interfaces of '%s' and '%s' need each other; one of the units has to use the other behind IMPLEMENTATION",
                     unit->name ? unit->name : name, file->name);
            errorParserHere(user, message);
        }
        addUse(file, unit);
        return;
    }

    char *path = findUnitFile(name);
    if (!path) {
        reportMissingUnit(unit_name);
        return;
    }
    if (file->depth >= MAX_UNIT_DEPTH) {
        char message[96];
        snprintf(message, sizeof(message), "units use one another more than %d deep", MAX_UNIT_DEPTH);
        errorParserHere(user, message);
    }
    refuseDeepNesting(user);
    appendDependencyPath(user, path);
    unit = newFile(name);
    unit->is_unit = true;
    unit->path = pscalInternName(path);
    unit->depth = file->depth + 1;
    unit->source = expandUnitIncludes(readUnitFile(path), path, user);
    free(path);
    char *conditioned = preprocessPascalDirectives(unit->source);
    if (conditioned) {
        free(unit->source);
        unit->source = conditioned;
    }
    unit->text = unit->source;
    addUse(file, unit);
    PascalSwitches outer = pscalLexerExchangeSwitches(pscalLexerDefaultSwitches());
    startParser(&unit->parser, &unit->lexer, unit->source, user->dependency_paths);
    unit->parser.file = unit;
    unit->switches = pscalLexerExchangeSwitches(outer);
    readUnit(unit, chunk);
}

/* `uses a, b;`, and the units it names; NULL when there is none. */
static AST *usesClause(Parser *parser, BytecodeChunk *chunk) {
    if (!parser->current_token || parser->current_token->type != TOKEN_USES) return NULL;
    eat(parser, TOKEN_USES);
    List *names = createList();
    while (parser->current_token && parser->current_token->type == TOKEN_IDENTIFIER) {
        char *name = parseUsesUnitName(parser);
        listAppend(names, name);
        free(name);
        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
            /* `uses a; b;` */
            Token *next = peekToken(parser);
            bool another = next && next->type == TOKEN_IDENTIFIER && !startsFinalization(parser, next);
            if (next) freeToken(next);
            if (!another) break;
            eat(parser, TOKEN_SEMICOLON);
        } else {
            break;
        }
    }
    int count = listSize(names);
    if (count == 0) {
        TokenType next = parser->current_token ? parser->current_token->type : TOKEN_EOF;
        if (next != TOKEN_CONST && next != TOKEN_TYPE && next != TOKEN_VAR && next != TOKEN_BEGIN && next != TOKEN_PROCEDURE &&
            next != TOKEN_FUNCTION && next != TOKEN_IMPLEMENTATION) {
            eat(parser, TOKEN_SEMICOLON);
        }
        freeList(names);
        return NULL;
    }
    eat(parser, TOKEN_SEMICOLON);
    AST *clause = newASTNode(AST_USES_CLAUSE, NULL);
    clause->unit_list = names;

    PascalFile *file = parser->file;
    for (int i = 0; i < count; i++) {
        if (isCompilersUnit(listGet(names, i))) loadUnit(parser, listGet(names, i), false, chunk);
    }
    for (int i = 0; i < count; i++) {
        if (!isCompilersUnit(listGet(names, i))) loadUnit(parser, listGet(names, i), false, chunk);
    }
    /* What a name means goes by the order in the clause. */
    for (int i = 0; i < count; i++) {
        for (int k = 0; k < file->use_count; k++) {
            if (strcasecmp(file->uses[k]->used_as, listGet(names, i)) != 0) continue;
            addUse(file, file->uses[k]);
            break;
        }
    }
    return clause;
}

static void readUnitStart(PascalFile *unit, BytecodeChunk *chunk) {
    Parser *parser = &unit->parser;
    eat(parser, TOKEN_UNIT);
    if (!currentTokenIsIdentifierLike(parser)) errorParser(parser, "Expected the unit's name after UNIT");
    unit->unit = newASTNode(AST_UNIT, parser->current_token);
    char name[MAX_SYMBOL_LENGTH];
    snprintf(name, sizeof(name), "%s", parser->current_token->value);
    toLowerString(name);
    unit->name = pscalInternName(name);
    parser->current_unit_name_context = unit->name;
    compilerSetCurrentUnitName(unit->name);
    eat(parser, TOKEN_IDENTIFIER);
    eat(parser, TOKEN_SEMICOLON);
    /* PSCAL's own units have theirs in front of the interface, Free Pascal's in it. */
    AST *uses = usesClause(parser, chunk);
    if (uses) addChild(unit->unit, uses);
    eat(parser, TOKEN_INTERFACE);
    uses = usesClause(parser, chunk);
    if (uses) addChild(unit->unit, uses);
    unit->stage = UNIT_HAS_USES;
}

/* What the interface declares, ready for units whose code comes before this one's. */
static void linkInterface(PascalFile *unit, BytecodeChunk *chunk) {
    annotateTypes(unit->unit, NULL, unit->unit);
    compileUnitInterface(unit->unit, chunk);
    linkUnit(unit->unit, unit->depth);
    unit->linked = true;
}

static void readUnitInterface(PascalFile *unit, BytecodeChunk *chunk) {
    Parser *parser = &unit->parser;
    parser->in_interface = true;
    setLeft(unit->unit, declarations(parser, true));
    parser->in_interface = false;
    unit->unit->symbol_table = buildUnitSymbolTable(unit->unit->left);
    pascalShareAbsoluteVariables(unit->unit->left);
    unit->stage = UNIT_HAS_INTERFACE;
    eat(parser, TOKEN_IMPLEMENTATION);
    bool needed = parser->current_token && parser->current_token->type == TOKEN_USES;
    for (const PascalFile *file = gFiles; file && !needed; file = file->next) needed = file->waits != 0;
    if (needed) linkInterface(unit, chunk);
    continueWaitingUnits(chunk);
    AST *uses = usesClause(parser, chunk);
    if (uses) addChild(unit->unit, uses);
}

/* The statements of an initialization or a finalization section, to FINALIZATION or END. */
static void unitStatements(Parser *parser, AST *into) {
    while (parser->current_token && parser->current_token->type != TOKEN_END && !atFinalization(parser)) {
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }
        addChild(into, statement(parser));
        TokenType next = parser->current_token ? parser->current_token->type : TOKEN_EOF;
        if (next != TOKEN_SEMICOLON && next != TOKEN_END && !atFinalization(parser)) {
            errorParser(parser, "Expected ';' or END after a statement of the unit");
        }
    }
}

static AST *unitExitCall(const char *name, VarType type, int line, int column) {
    Token *token = newToken(TOKEN_IDENTIFIER, name, line, column);
    AST *call = newASTNode(AST_PROCEDURE_CALL, token);
    freeToken(token);
    setTypeAST(call, type);
    return call;
}

static void readUnitImplementation(PascalFile *unit, BytecodeChunk *chunk) {
    Parser *parser = &unit->parser;
    setExtra(unit->unit, declarations(parser, false));
    if (parser->current_token && parser->current_token->type == TOKEN_BEGIN) {
        setRight(unit->unit, compoundStatement(parser));
    } else {
        AST *body = newASTNode(AST_COMPOUND, NULL);
        if (parser->current_token && parser->current_token->type == TOKEN_INITIALIZATION) {
            eat(parser, TOKEN_INITIALIZATION);
            unitStatements(parser, body);
        }
        if (atFinalization(parser)) {
            int line = parser->current_token->line, column = parser->current_token->column;
            eat(parser, TOKEN_IDENTIFIER);
            AST *section = newASTNode(AST_COMPOUND, NULL);
            unitStatements(parser, section);
            addChild(section, unitExitCall("__pas_exit_done", TYPE_VOID, line, column));
            AST *when = newASTNode(AST_IF, NULL);
            setLeft(when, unitExitCall("__pas_at_exit", TYPE_BOOLEAN, line, column));
            setRight(when, section);
            addChild(body, when);
        }
        setRight(unit->unit, body);
        eat(parser, TOKEN_END);
    }
    eat(parser, TOKEN_PERIOD);
    if (parser->current_token) freeToken(parser->current_token);
    parser->current_token = NULL;
    parser->current_unit_name_context = NULL;
    unit->text = NULL;
    free(unit->source);
    unit->source = NULL;

    // Annotate first so the compiler has accurate type info
    pascalNameFields(unit->unit);
    annotateTypes(unit->unit, NULL, unit->unit);
    pascalLowerUnit(unit->unit);
    annotateTypes(unit->unit, NULL, unit->unit);
    // As main.c does with the program: `not` of an integer gets its meaning there.
    optimizePascalAST(unit->unit);
    // The routines get their addresses here, which the names linkUnit enters refer to.
    if (!unit->linked) compileUnitInterface(unit->unit, chunk);
    compileUnitImplementation(unit->unit, chunk);
    linkUnit(unit->unit, unit->depth);
    unit->stage = UNIT_IS_DONE;
}

/* Reads on from where the unit stopped, to its end or to where it has to wait. */
static void readUnit(PascalFile *unit, BytecodeChunk *chunk) {
    PascalFile *outer = gFileBeingRead;
    PascalSwitches outer_switches = pscalLexerExchangeSwitches(unit->switches);
    const char *outer_name = compilerCurrentUnitName();
    gFileBeingRead = unit;
    compilerSetCurrentUnitName(unit->name);
    if (unit->stage == UNIT_STARTS) {
        readUnitStart(unit, chunk);
        if (isUnitBlocked(unit, 0)) unitWaits(unit);
    }
    if (!unit->waits && unit->stage == UNIT_HAS_USES) {
        readUnitInterface(unit, chunk);
        if (isUnitBlocked(unit, 0) || usesWaitingUnit(unit)) unitWaits(unit);
    }
    if (!unit->waits && unit->stage == UNIT_HAS_INTERFACE) readUnitImplementation(unit, chunk);
    unit->switches = pscalLexerExchangeSwitches(outer_switches);
    compilerSetCurrentUnitName(outer_name);
    gFileBeingRead = outer;
}

// Where the current token starts. The lexer has already scanned past it, so its
// own position is only a fallback for when there is no current token.
static void currentTokenPosition(Parser *parser, int *line, int *column) {
    if (parser->current_token) {
        *line = parser->current_token->line;
        *column = parser->current_token->column;
    } else if (parser->lexer) {
        *line = parser->lexer->line;
        *column = parser->lexer->column;
    } else {
        *line = 0;
        *column = 0;
    }
}

static void beginErrorMessage(int line, int column) {
    fprintf(stderr, "Parser error at %s: ", pscalPlaceName(line, column));
}

void errorParser(Parser *parser, const char *msg) {
    if (astTooDeepLine(NULL)) {
        errorParserHere(parser, PSCAL_NESTED_TOO_DEEPLY);
    }
    int line, column;
    currentTokenPosition(parser, &line, &column);
    beginErrorMessage(line, column);
    fprintf(stderr, "%s (found token: %s)\n", msg,
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "EOF");
    pascal_parser_error_count++;
    pascalParseStop();
}

// errorParser at an explicit position, for errors whose cause is not the
// current token.
static void errorParserAt(int line, int column, const char *msg) {
    if (astTooDeepLine(NULL)) {
        // What else seems wrong comes from what there was no room to look into.
        msg = PSCAL_NESTED_TOO_DEEPLY;
    }
    beginErrorMessage(line, column);
    fprintf(stderr, "%s\n", msg);
    pascal_parser_error_count++;
    pascalParseStop();
}

// errorParser for messages that already name the current token, where the
// "(found token: ...)" suffix would only repeat it.
static void errorParserHere(Parser *parser, const char *msg) {
    int line, column;
    currentTokenPosition(parser, &line, &column);
    errorParserAt(line, column, msg);
}

/* Asked by every function that a program's nesting goes through. */
static void refuseDeepNesting(Parser *parser) {
    if (pscalStackLow()) {
        errorParserHere(parser, PSCAL_NESTED_TOO_DEEPLY);
    }
}

// Reports an ELSE found where a statement, or the separator after one, was
// expected. ifStatement consumes every ELSE that has a matching 'if ... then',
// so this one is orphaned -- nearly always by the C habit of ending the THEN
// branch with ';', which in Pascal ends the whole IF.
static void errorOrphanElse(Parser *parser) {
    if (parser->prev_token_type == TOKEN_SEMICOLON) {
        char error_msg[320];
        snprintf(error_msg, sizeof(error_msg),
                 "';' before 'else' is not allowed. hint: in Pascal ';' separates "
                 "statements, so this one ends the 'if' and leaves the 'else' on "
                 "line %d with nothing to attach to -- remove the ';'.",
                 pscalPlainLine(parser->current_token->line));
        errorParserAt(parser->prev_token_line, parser->prev_token_column, error_msg);
    } else {
        errorParserHere(parser, "'else' without a matching 'if ... then'.");
    }
}

/* Routines of standard Pascal and Free Pascal's System unit. A program's own
 * routine with one of these names is worth a warning; a builtin that only
 * PSCAL has (factorial, fibonacci, ...) is a name an FPC program cannot know
 * about, so replacing it says nothing. */
static bool pascalIsStandardRoutineName(const char *name) {
    static const char *const kStandard[] = {
        "abs", "append", "arctan", "assign", "assigned", "blockread", "blockwrite",
        "break", "chr", "close", "concat", "continue", "copy", "cos", "dec",
        "delete", "dispose", "eof", "eoln", "erase", "exclude", "exit", "exp",
        "filepos", "filesize", "fillchar", "frac", "freemem", "getmem", "halt",
        "hi", "high", "inc", "include", "insert", "int", "ioresult", "length",
        "ln", "lo", "low", "lowercase", "move", "new", "odd", "ord", "paramcount",
        "paramstr", "pi", "pos", "pred", "random", "randomize", "read", "readln",
        "rename", "reset", "rewrite", "round", "seek", "seekeof", "seekeoln",
        "setlength", "sin", "sizeof", "sqr", "sqrt", "str", "succ", "swap",
        "trunc", "truncate", "upcase", "val", "write", "writeln", NULL
    };
    if (!name) return false;
    for (int i = 0; kStandard[i]; i++) {
        if (strcasecmp(name, kStandard[i]) == 0) return true;
    }
    return false;
}

void addProcedure(Parser *parser, AST *proc_decl_ast_original, const char* unit_context_name_param_for_addproc, HashTable *proc_table_param) {
    // Create the name for the symbol table. This might involve mangling
    // with unit_context_name_param_for_addproc if it's not NULL.
    // For simplicity, let's assume for now the name is directly from the token,
    // and unit qualification is handled by lookup.
    // You will need to implement proper name construction here.

    const char *proc_name_original = proc_decl_ast_original->token->value;
    const char *plain_name = pscalPlainName(proc_name_original);

    if (isBuiltin(plain_name) && pascalIsStandardRoutineName(plain_name)) {
        bool suppress_override_warning = false;
        if (parser && parser->lexer) {
            suppress_override_warning = lexerConsumeOverrideBuiltinDirective(parser->lexer, plain_name);
        }
        if (!suppress_override_warning) {
        const char* kind = (proc_decl_ast_original->type == AST_FUNCTION_DECL) ?
                           "function" : "procedure";
        fprintf(stderr,
                "Warning: user-defined %s '%s' overrides builtin of the same name.\n",
                kind, plain_name);
        }
    }

    char *name_for_table = strdup(proc_name_original); // Start with a copy
    if (!name_for_table) {
        fprintf(stderr, "Memory allocation error for name_for_table in addProcedure\n");
        pascalParseStop();
    }
    // Convert name_for_table to lowercase for consistent lookup
    for (int i = 0; name_for_table[i]; i++) {
        name_for_table[i] = tolower((unsigned char)name_for_table[i]);
    }

    // If unit_context_name_param_for_addproc is provided, prepend it: "unit.proc"
    if (unit_context_name_param_for_addproc && unit_context_name_param_for_addproc[0] != '\0') {
        // Dynamically create "unit.proc"
        size_t unit_len = strlen(unit_context_name_param_for_addproc);
        size_t proc_len = strlen(name_for_table);
        size_t required_size = unit_len + 1 + proc_len + 1;
        char* mangled_name = malloc(required_size); // Allocate exact required size
          
        if (!mangled_name) {
            fprintf(stderr, "Malloc failed for mangled_name in addProcedure\n");
            free(name_for_table);
            pascalParseStop();
        }
        int chars_written = snprintf(mangled_name, required_size, "%s.%s",
                                             unit_context_name_param_for_addproc, name_for_table);

                // Check for snprintf errors or truncation.
                // snprintf returns the number of characters that *would have been written* if enough space
                // had been available, *excluding* the null terminator.
                // So, if chars_written is negative (error) or >= required_size (truncation would have occurred
                // if buffer was smaller, though here required_size should be exact), it's an issue.
        if (chars_written < 0 || (size_t)chars_written >= required_size) {
            fprintf(stderr, "Error or truncation occurred with snprintf in addProcedure for mangled_name. Chars written: %d, Buffer size: %zu\n",
                    chars_written, required_size);
            free(mangled_name); // Free the buffer allocated for mangled_name
            free(name_for_table); // Free the original name_for_table
            pascalParseStop(); // Or handle error more gracefully
        }
        free(name_for_table); // Free the previously strdup'd name
        name_for_table = mangled_name; // Use the new mangled name
    }

    Symbol* existing_sym = proc_table_param ? hashTableLookup(proc_table_param, name_for_table) : NULL;
    if (existing_sym && existing_sym->is_alias && !existing_sym->type_def &&
        !(unit_context_name_param_for_addproc && unit_context_name_param_for_addproc[0] != '\0')) {
        /* The name so far meant a unit's routine (linkUnit's alias). The
         * program's own routine of that name takes it, as in Free Pascal;
         * the unit's stays reachable as Unit.Name. */
        existing_sym->is_alias = false;
        existing_sym->real_symbol = NULL;
        existing_sym->is_defined = false;
        existing_sym->bytecode_address = 0;
        existing_sym->locals_count = 0;
    }
    if (existing_sym && existing_sym->is_defined) {
        /* A second routine of this name in the same scope. Only a forward or
         * interface declaration may come first (it is not yet defined); a
         * routine with a body may not be declared again. Pascal has no
         * overloading here: the later one used to replace the earlier
         * silently, so every call went to whichever came last. */
        int line = proc_decl_ast_original->token ? proc_decl_ast_original->token->line : 0;
        int firstLine = (existing_sym->type_def && existing_sym->type_def->token)
                            ? existing_sym->type_def->token->line : 0;
        const char *kind = (proc_decl_ast_original->type == AST_FUNCTION_DECL) ? "function" : "procedure";
        fprintf(stderr, "%s: Duplicate %s '%s', already declared at L%d.\n",
                pscalLineName(line), kind, plain_name, firstLine);
        pascal_parser_error_count++;
        free(name_for_table);
        return;
    }
    if (existing_sym) {
        // An entry from the interface already exists. Update it with the implementation's AST.
        #ifdef DEBUG
        fprintf(stderr, "[DEBUG addProcedure] Routine '%s' already exists. Updating definition.\n", name_for_table);
        #endif

        /* Default values written on the forward or interface declaration
         * stay with the routine when its body repeats the header without
         * them. */
        AST *newDef = copyAST(proc_decl_ast_original);
        if (existing_sym->type_def && newDef) {
            AST *oldDef = existing_sym->type_def;
            for (int i = 0; i < oldDef->child_count && i < newDef->child_count; i++) {
                AST *oldParam = oldDef->children[i];
                AST *newParam = newDef->children[i];
                if (oldParam && newParam && oldParam->type == AST_VAR_DECL &&
                    newParam->type == AST_VAR_DECL && oldParam->left && !newParam->left) {
                    setLeft(newParam, copyAST(oldParam->left));
                }
            }
        }

        // Free the old, incomplete AST from the interface declaration.
        if (existing_sym->type_def) {
            freeAST(existing_sym->type_def);
        }

        // Replace it with a deep copy of the new, complete AST from the implementation.
        existing_sym->type_def = newDef;

        // Also update the type in case it's a function with a forward declaration.
        if (proc_decl_ast_original->type == AST_FUNCTION_DECL) {
            existing_sym->type = proc_decl_ast_original->var_type;
        }

        // Ensure arity matches the declaration's parameter count
        existing_sym->arity = proc_decl_ast_original->child_count;
        existing_sym->is_inline = proc_decl_ast_original->is_inline;
        existing_sym->is_defined = !proc_decl_ast_original->is_forward_decl;

        // The update is complete. Free the constructed name and return.
        free(name_for_table);
        return;
    }


    // Zeroed: the fields not set below (is_body_compiled among them, which
    // the compiler reads at calls to a forward-declared routine) start clear.
    Symbol *sym = (Symbol *)calloc(1, sizeof(Symbol));
    if (!sym) {
        fprintf(stderr, "Memory allocation error in addProcedure for Symbol struct\n");
        free(name_for_table);
        pascalParseStop();
    }

    sym->name = name_for_table; // name_for_table is already a strdup'd and potentially mangled copy

    // Store a DEEP COPY of the AST declaration node
    sym->type_def = copyAST(proc_decl_ast_original);
    if (!sym->type_def && proc_decl_ast_original) { // If copyAST failed but original AST existed
        fprintf(stderr, "Critical Error: copyAST failed for procedure '%s'. Heap corruption likely.\n", pscalPlainName(sym->name));
        if (sym->name) free(sym->name);
        free(sym);
        pascalParseStop();
    }

    // Ensure parameter declarations in the copied AST retain full array type information
    if (sym->type_def && proc_decl_ast_original) {
        int param_count = sym->type_def->child_count;
        if (proc_decl_ast_original->child_count < param_count) {
            param_count = proc_decl_ast_original->child_count;
        }
        for (int i = 0; i < param_count; i++) {
            AST *orig_param = proc_decl_ast_original->children[i];
            AST *copied_param = sym->type_def->children[i];
            if (!orig_param || !copied_param) continue;
            if (orig_param->var_type == TYPE_ARRAY) {
                copied_param->var_type = TYPE_ARRAY;
                if (!copied_param->right && orig_param->right) {
                    copied_param->right = copyAST(orig_param->right);
                    if (copied_param->right) {
                        copied_param->right->parent = copied_param;
                    }
                }
                copied_param->type_def = copied_param->right;
            }
        }
    }

    // The types of what a call needs. What the body's names mean is known
    // when the whole program is read, and nothing takes the copy's body.
    for (int i = 0; i < sym->type_def->child_count; i++) {
        annotateTypes(sym->type_def->children[i], sym->type_def, sym->type_def);
    }
    if (sym->type_def->type == AST_FUNCTION_DECL) annotateTypes(sym->type_def->right, sym->type_def, sym->type_def);

    // Determine the symbol's type based on the original AST declaration node's var_type
    if (proc_decl_ast_original->type == AST_FUNCTION_DECL) {
        // For functions, 'proc_decl_ast_original->var_type' should have been set
        // in registerBuiltinFunction to the function's actual return type.
        if (proc_decl_ast_original->var_type != TYPE_VOID) {
            sym->type = proc_decl_ast_original->var_type;
        } else {
            // This case means registerBuiltinFunction set dummy->var_type to VOID for an AST_FUNCTION_DECL,
            // or it was corrupted. This implies an issue in registerBuiltinFunction's setup or heap corruption.
            fprintf(stderr, "Warning: Function '%s' (AST type: %s) has an effective VOID return type based on its declaration's var_type. Check registerBuiltinFunction setup.\n",
                    pscalPlainName(sym->name), astTypeToString(proc_decl_ast_original->type));
            sym->type = TYPE_VOID; // Fallback, but this indicates a setup problem.
        }
    } else { // AST_PROCEDURE_DECL
        sym->type = TYPE_VOID;
    }

    sym->value = NULL; // Procedures/functions don't have a 'value' in the same way variables do
    sym->is_const = false;
    sym->is_alias = false;
    sym->is_local_var = false;
    sym->is_inline = proc_decl_ast_original->is_inline;
    sym->closure_captures = false;
    sym->closure_escapes = false;
    sym->next = NULL;
    sym->enclosing = NULL;
    sym->is_defined = !proc_decl_ast_original->is_forward_decl; // Only mark defined when a body is present
    sym->bytecode_address = -1; // -1 can indicate no address assigned yet.
    sym->arity = proc_decl_ast_original->child_count; // Store parameter count for builtins and declarations
    sym->locals_count = 0;      // Will be updated later.
    sym->slot_index = -1;
    sym->real_symbol = NULL;
    sym->upvalue_count = 0;

    if (proc_table_param) {
        hashTableInsert(proc_table_param, sym);
    } else {
        fprintf(stderr, "CRITICAL Error: procedure table parameter is NULL before addProcedure call.\n");
        if (sym->name) free(sym->name);
        if (sym->type_def) freeAST(sym->type_def);
        free(sym);
        pascalParseStop();
    }
    
    // Optional Debug Print
    #ifdef DEBUG
    if (dumpExec) {
        fprintf(stderr, "[DEBUG parser.c addProcedure] Added routine '%s' to procedure table %p. Copied AST node at %p. Symbol type: %s\n",
                sym->name, (void*)proc_table_param, (void*)sym->type_def, varTypeToString(sym->type));
    }
    #endif
}


// In emkey1/pscal/pscal-working/src/parser.c
// Make sure DEBUG_PRINT is defined, e.g., in utils.h or globals.h:
// #ifdef DEBUG
// #define DEBUG_PRINT(fmt, ...) fprintf(stdout, "[DEBUG %s:%d] " fmt, __FUNCTION__, __LINE__, ##__VA_ARGS__)
// #else
// #define DEBUG_PRINT(fmt, ...)
// #endif

static bool pascalWordInSource(const char *text, const char *word) {
    size_t n = strlen(word);
    for (const char *p = text; *p; p++) {
        if (tolower((unsigned char)*p) != word[0]) continue;
        if (p != text && (isalnum((unsigned char)p[-1]) || p[-1] == '_')) continue;
        if (strncasecmp(p, word, n) != 0) continue;
        if (isalnum((unsigned char)p[n]) || p[n] == '_') continue;
        return true;
    }
    return false;
}

/* The program names a routine of SysUtils, and may not say that it uses the unit. */
static bool pascalSourceNeedsSysUtils(Parser *parser) {
    static const char *const names[] = {
        "strtoint", "strtoint64", "strtointdef", "strtoint64def", "strtofloat", "strtofloatdef",
        "trystrtoint", "trystrtoint64", "trystrtofloat", "floattostr",
        "sametext", "isnan", "isinfinite", "iszero", "samevalue", "booltostr", "strtobool", "inttohex", "gettempdir", "deletefile",
        "encodedate", "encodetime", "decodedate", "decodetime", "getlocaltime",
        /* The reference lists these as working with or without the uses. */
        "uppercase", "lowercase", "trim", "trimleft", "trimright", "quotedstr", "directoryexists",
        /* Type helpers, rewritten into SysUtils routines (n.ToHexString). */
        "tostring", "tohexstring", "toupper", "tolower", "padleft", "padright",
        "startswith", "endswith", "indexof", "lastindexof", "indexofany", "lastindexofany",
        "substring", "tointeger", "toint64", "todouble", "toboolean", "isempty", "countchar",
        "quotedstring", "dequotedstring", "tochararray", "isnullorempty", "tryparse",
        "lastdelimiter", "isnan", "isinfinity", "ispositiveinfinity", "isnegativeinfinity"
    };
    if (!parser || !parser->lexer || !parser->lexer->text) return false;
    for (size_t i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        if (pascalWordInSource(parser->lexer->text, names[i])) return true;
    }
    /* `array of const`: its TVarRec and vt* constants are SysUtils'. */
    for (const char *p = parser->lexer->text; *p; p++) {
        if (strncasecmp(p, "of", 2) != 0 || (p != parser->lexer->text && (isalnum((unsigned char)p[-1]) || p[-1] == '_')))
            continue;
        const char *q = p + 2;
        if (!isspace((unsigned char)*q)) continue;
        while (isspace((unsigned char)*q)) q++;
        if (strncasecmp(q, "const", 5) == 0 && !isalnum((unsigned char)q[5]) && q[5] != '_') return true;
    }
    return false;
}

/* A unit name in a uses clause: an identifier, or Free Pascal's dotted
 * form (Generics.Collections, System.SysUtils). Returns a malloc'd name.
 * Units built on classes and generics, which PSCAL Pascal does not have,
 * are refused here with that reason rather than skipped. */
static char *parseUsesUnitName(Parser *parser) {
    int line = 0, column = 0;
    currentTokenPosition(parser, &line, &column);
    char name[MAX_SYMBOL_LENGTH * 2];
    snprintf(name, sizeof(name), "%s", pscalPlainName(parser->current_token->value));
    eat(parser, TOKEN_IDENTIFIER);
    while (parser->current_token && parser->current_token->type == TOKEN_PERIOD) {
        Token *next = peekToken(parser);
        bool more = next && tokenIsIdentifierLike(next);
        if (next) freeToken(next);
        if (!more) break;
        eat(parser, TOKEN_PERIOD);
        size_t used = strlen(name);
        snprintf(name + used, sizeof(name) - used, ".%s", parser->current_token->value);
        eat(parser, parser->current_token->type);
    }
    static const char *const kClassUnits[] = { "generics.collections", "generics.defaults", "fgl",
                                                "contnrs", "rtti", "system.generics.collections",
                                                "system.generics.defaults" };
    for (size_t i = 0; i < sizeof(kClassUnits) / sizeof(kClassUnits[0]); i++) {
        if (strcasecmp(name, kClassUnits[i]) == 0) {
            char msg[MAX_SYMBOL_LENGTH * 2 + 128];
            snprintf(msg, sizeof(msg),
                     "unit '%s' is not available: it is built on classes and generics, which PSCAL Pascal does not have",
                     pscalPlainName(name));
            errorParserAt(line, column, msg);
        }
    }
    /* Delphi's namespaced RTL names: System.SysUtils is SysUtils,
     * System.Math is Math. */
    if (strncasecmp(name, "system.", 7) == 0 && name[7] != '\0') {
        return strdup(name + 7);
    }
    return strdup(name);
}

static AST *buildProgramASTAfterHeader(Parser *main_parser, BytecodeChunk* chunk,
                                      Token *copiedProgToken, AST *prog_name_node);

static AST *buildProgram(Parser *main_parser, BytecodeChunk* chunk);

/* NULL after an error, which has been reported. What had been read by then is not freed. */
AST *buildProgramAST(Parser *main_parser, BytecodeChunk* chunk) {
    jmp_buf after_error;
    if (setjmp(after_error)) {
        return NULL;
    }
    pascalParseStopAt(&after_error);
    AST *program = buildProgram(main_parser, chunk);
    int too_deep = astTooDeepLine(program);
    if (too_deep) {
        errorParserAt(too_deep, 1, PSCAL_NESTED_TOO_DEEPLY);
    }
    pascalParseStopAt(NULL);
    return program;
}

static AST *buildProgram(Parser *main_parser, BytecodeChunk* chunk) {
    gJoinIsName = false;
    gSpawnIsName = false;
    startCompilation(main_parser);
    resetCompilerConstants();
    /* The `program Name;` header is optional, as in Free Pascal and Turbo
     * Pascal: a file may start with uses, declarations or begin. */
    if (main_parser->current_token && main_parser->current_token->type != TOKEN_PROGRAM) {
        int line = main_parser->current_token->line;
        int column = main_parser->current_token->column;
        Token *progTok = newToken(TOKEN_PROGRAM, "program", line, column);
        Token *nameTok = newToken(TOKEN_IDENTIFIER, "program", line, column);
        AST *nameNode = newASTNode(AST_VARIABLE, nameTok);
        freeToken(nameTok);
        return buildProgramASTAfterHeader(main_parser, chunk, progTok, nameNode);
    }
    Token *copiedProgToken = copyToken(main_parser->current_token);
    if (!copiedProgToken && main_parser->current_token) { /* Malloc error check */ pascalParseStop(); }
    DEBUG_PRINT("buildProgramAST: About to eat PROGRAM. Current: %s ('%s')\n", main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE", main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
    eat(main_parser, TOKEN_PROGRAM);

    Token *progNameCopied = copyToken(main_parser->current_token);
    if (!progNameCopied && main_parser->current_token) { /* Malloc error check */ freeToken(copiedProgToken); pascalParseStop(); }
    DEBUG_PRINT("buildProgramAST: About to eat IDENTIFIER (prog name). Current: %s ('%s')\n", main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE", main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
    eat(main_parser, TOKEN_IDENTIFIER);

    AST *prog_name_node = newASTNode(AST_VARIABLE, progNameCopied);
    main_parser->file->name = pscalInternName(progNameCopied->value);
    freeToken(progNameCopied); // newASTNode makes its own copy

    if (main_parser->current_token && main_parser->current_token->type == TOKEN_LPAREN) {
        DEBUG_PRINT("buildProgramAST: About to eat LPAREN after program name. Current: %s ('%s')\n",
                    main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE",
                    main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
        eat(main_parser, TOKEN_LPAREN);

        while (currentTokenIsIdentifierLike(main_parser)) {
            DEBUG_PRINT("buildProgramAST: About to eat IDENTIFIER in program file list. Current: %s ('%s')\n",
                        main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE",
                        main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
            eat(main_parser, TOKEN_IDENTIFIER);
            if (main_parser->current_token && main_parser->current_token->type == TOKEN_COMMA) {
                DEBUG_PRINT("buildProgramAST: About to eat COMMA in program file list. Current: %s ('%s')\n",
                            main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE",
                            main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
                eat(main_parser, TOKEN_COMMA);
            } else {
                break;
            }
        }

        DEBUG_PRINT("buildProgramAST: About to eat RPAREN after program file list. Current: %s ('%s')\n",
                    main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE",
                    main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
        eat(main_parser, TOKEN_RPAREN);
    }

    DEBUG_PRINT("buildProgramAST: About to eat SEMICOLON (after prog name). Current: %s ('%s')\n",
                main_parser->current_token ? tokenTypeToString(main_parser->current_token->type) : "NULL_TOKEN_TYPE",
                main_parser->current_token && main_parser->current_token->value ? main_parser->current_token->value : "NULL_TOKEN_VALUE");
    eat(main_parser, TOKEN_SEMICOLON);
    return buildProgramASTAfterHeader(main_parser, chunk, copiedProgToken, prog_name_node);
}

/* Everything after `program Name;` (or where it would be). Takes ownership
 * of copiedProgToken and prog_name_node. */
static AST *buildProgramASTAfterHeader(Parser *main_parser, BytecodeChunk* chunk,
                                      Token *copiedProgToken, AST *prog_name_node) {
    /* PSCAL has most of SysUtils built in, so programs leave the uses clause
     * out. The conversions that raise are written in Pascal, in the unit:
     * load it when the program names one, whether or not it asks for it. */
    if (pascalSourceNeedsSysUtils(main_parser)) loadUnit(main_parser, "SysUtils", true, chunk);
    AST *uses_clause = usesClause(main_parser, chunk);
    for (const PascalFile *file = gFiles; file; file = file->next) {
        if (!file->waits) continue;
        char message[MAX_SYMBOL_LENGTH + 64];
        snprintf(message, sizeof(message), "unit '%s' waits for a unit that waits for it", file->used_as);
        errorParserHere(main_parser, message);
    }

    AST *block_node = block(main_parser);

    /* SysUtils named in a uses clause: the program's first statement turns
     * its runtime errors into exceptions (vmPascalUsesSysUtils). */
    if (gPascalUsesSysUtils && block_node && block_node->child_count >= 2 && block_node->children[1] &&
        block_node->children[1]->type == AST_COMPOUND) {
        AST *comp = block_node->children[1];
        Token *t = newToken(TOKEN_IDENTIFIER, "__pas_sysutils_on", comp->token ? comp->token->line : 0, 0);
        AST *call = newASTNode(AST_PROCEDURE_CALL, t);
        freeToken(t);
        setTypeAST(call, TYPE_VOID);
        addChild(comp, call);
        memmove(&comp->children[1], &comp->children[0], (size_t)(comp->child_count - 1) * sizeof(AST *));
        comp->children[0] = call;
    }

    AST *programNode = newASTNode(AST_PROGRAM, copiedProgToken);
    if (!programNode) { /* Malloc error, cleanup... */ }

    setLeft(programNode, prog_name_node);
    setRight(programNode, block_node);
    if(uses_clause) {
        addChild(programNode, uses_clause);
    }
    freeToken(copiedProgToken);

    return programNode;
}

static bool initTakesAddress(AST *n) {
    if (!n || astNoRoomFor(n)) return false;
    if (n->type == AST_ADDR_OF) return true;
    if (initTakesAddress(n->left) || initTakesAddress(n->right)) return true;
    for (int i = 0; i < n->child_count; i++) if (initTakesAddress(n->children[i])) return true;
    return false;
}

static AST *resolveInitType(AST *t) {
    for (int guard = 0; t && guard < 16; guard++) {
        if (t->type == AST_ARRAY_TYPE || t->type == AST_RECORD_TYPE) return t;
        if (t->type == AST_TYPE_DECL && t->left) { t = t->left; continue; }
        if (t->type == AST_TYPE_REFERENCE && t->right) { t = t->right; continue; }
        if ((t->type == AST_TYPE_REFERENCE || t->type == AST_TYPE_IDENTIFIER) && t->token && t->token->value) {
            AST *n = lookupType(t->token->value);
            if (!n || n == t) return t;
            t = n;
            continue;
        }
        return t;
    }
    return t;
}

static AST *initRecordFieldType(AST *rec, const char *name) {
    for (int i = 0; rec && i < rec->child_count; i++) {
        AST *g = rec->children[i];
        if (!g || g->type != AST_VAR_DECL) continue;
        for (int j = 0; j < g->child_count; j++) {
            AST *f = g->children[j];
            if (f && f->token && f->token->value && strcasecmp(f->token->value, name) == 0) return g->right;
        }
    }
    return NULL;
}

/* Statements that give `target` the value of a typed constant's or a
 * variable's initializer, one element and one field at a time. False when
 * the initializer has a shape this does not take apart. */
static bool buildInitAssignments(AST *target, AST *init, AST *type, AST *out) {
    if (astNoRoomFor(init)) return false;
    AST *t = resolveInitType(type);
    if (t && t->type == AST_ARRAY_TYPE && init && init->type == AST_ARRAY_LITERAL &&
        t->child_count == 1 && t->children[0] && t->children[0]->type != AST_SUBRANGE) {
        /* An array indexed by an enumeration, `array[TState] of THandler`:
         * the elements go to its members in order. */
        AST *et = resolveInitType(t->children[0]);
        if (!et || et->type != AST_ENUM_TYPE || init->child_count > et->child_count) return false;
        for (int k = 0; k < init->child_count; k++) {
            AST *member = et->children[k];
            if (!member || !member->token) return false;
            AST *idx = newASTNode(AST_VARIABLE, member->token);
            setTypeAST(idx, TYPE_ENUM);
            AST *elem = newASTNode(AST_ARRAY_ACCESS, NULL);
            setLeft(elem, copyAST(target));
            addChild(elem, idx);
            bool ok = buildInitAssignments(elem, init->children[k], t->right, out);
            freeAST(elem);
            if (!ok) return false;
        }
        return true;
    }
    if (t && t->type == AST_ARRAY_TYPE && init && init->type == AST_ARRAY_LITERAL) {
        if (t->child_count != 1 || !t->children[0] || t->children[0]->type != AST_SUBRANGE) return false;
        Value lo = evaluateCompileTimeValue(t->children[0]->left);
        if (VALUE_TYPE(lo) == TYPE_ENUM) {
            /* array[sA..sC] (how an enumeration index arrives): the
             * elements go to the members from the low one on. */
            AST *et = resolveInitType(AS_ENUM(lo).enum_type_def);
            int first = AS_ENUM(lo).ordinal;
            freeValue(&lo);
            if (!et || et->type != AST_ENUM_TYPE || first < 0 ||
                first + init->child_count > et->child_count) return false;
            for (int k = 0; k < init->child_count; k++) {
                AST *member = et->children[first + k];
                if (!member || !member->token) return false;
                AST *idx = newASTNode(AST_VARIABLE, member->token);
                setTypeAST(idx, TYPE_ENUM);
                AST *elem = newASTNode(AST_ARRAY_ACCESS, NULL);
                setLeft(elem, copyAST(target));
                addChild(elem, idx);
                bool ok = buildInitAssignments(elem, init->children[k], t->right, out);
                freeAST(elem);
                if (!ok) return false;
            }
            return true;
        }
        if (!isIntegerFamilyType(VALUE_TYPE(lo))) { freeValue(&lo); return false; }
        long long base = AS_INTEGER(lo);
        freeValue(&lo);
        for (int k = 0; k < init->child_count; k++) {
            char txt[32];
            snprintf(txt, sizeof(txt), "%lld", base + k);
            Token *it = newToken(base + k < 0 ? TOKEN_INTEGER_CONST : TOKEN_INTEGER_CONST, txt, 0, 0);
            AST *idx;
            if (base + k < 0) {
                char pos[32];
                snprintf(pos, sizeof(pos), "%lld", -(base + k));
                Token *pt = newToken(TOKEN_INTEGER_CONST, pos, 0, 0);
                Token *mt = newToken(TOKEN_MINUS, "-", 0, 0);
                AST *num = newASTNode(AST_NUMBER, pt);
                setTypeAST(num, TYPE_INTEGER);
                idx = newASTNode(AST_UNARY_OP, mt);
                setLeft(idx, num);
                setTypeAST(idx, TYPE_INTEGER);
                freeToken(pt); freeToken(mt);
            } else {
                idx = newASTNode(AST_NUMBER, it);
                setTypeAST(idx, TYPE_INTEGER);
            }
            freeToken(it);
            AST *elem = newASTNode(AST_ARRAY_ACCESS, NULL);
            setLeft(elem, copyAST(target));
            addChild(elem, idx);
            bool ok = buildInitAssignments(elem, init->children[k], t->right, out);
            freeAST(elem);
            if (!ok) return false;
        }
        return true;
    }
    if (t && t->type == AST_RECORD_TYPE && init && init->type == AST_RECORD_LITERAL) {
        for (int k = 0; k < init->child_count; k++) {
            AST *fa = init->children[k];
            if (!fa || fa->type != AST_ASSIGN || !fa->left || !fa->left->token || !fa->left->token->value) return false;
            AST *ftype = initRecordFieldType(t, fa->left->token->value);
            if (!ftype) return false;
            AST *field = newASTNode(AST_FIELD_ACCESS, fa->left->token);
            setLeft(field, copyAST(target));
            bool ok = buildInitAssignments(field, fa->right, ftype, out);
            freeAST(field);
            if (!ok) return false;
        }
        return true;
    }
    if (!init || init->type == AST_ARRAY_LITERAL || init->type == AST_RECORD_LITERAL) return false;
    AST *assign = newASTNode(AST_ASSIGN, NULL);
    setLeft(assign, copyAST(target));
    setRight(assign, copyAST(init));
    addChild(out, assign);
    return true;
}

/* A program's typed constant or variable whose initializer takes an address,
 * `Ops: array[1..2] of TF = (@Add, @Sub)`, is given its value when the
 * program starts: routine addresses are not known while declarations are
 * compiled. A typed constant is writable storage in Free Pascal, so it
 * becomes a variable. */
static void moveAddressInitializers(AST *decls, AST *prelude) {
    if (astNoRoomFor(decls)) return;
    for (int i = 0; decls && i < decls->child_count; i++) {
        AST *d = decls->children[i];
        if (!d) continue;
        if (d->type == AST_COMPOUND) { moveAddressInitializers(d, prelude); continue; }
        bool isConst = d->type == AST_CONST_DECL && d->right && d->token;
        bool isVar = d->type == AST_VAR_DECL && d->right && d->child_count == 1 && d->children[0] &&
                     d->children[0]->type == AST_VARIABLE;
        if ((!isConst && !isVar) || !d->left || !initTakesAddress(d->left)) continue;
        AST *target = isConst ? newASTNode(AST_VARIABLE, d->token) : copyAST(d->children[0]);
        AST *stmts = newASTNode(AST_COMPOUND, NULL);
        bool ok = buildInitAssignments(target, d->left, d->right, stmts);
        freeAST(target);
        if (!ok) { freeAST(stmts); continue; }
        AST *init = d->left;
        d->left = NULL;
        freeAST(init);
        if (isConst) {
            AST *name = newASTNode(AST_VARIABLE, d->token);
            d->type = AST_VAR_DECL;
            freeToken(d->token);
            d->token = NULL;
            addChild(d, name);
            if (d->right) setTypeAST(d, d->right->var_type);
        }
        for (int k = 0; k < stmts->child_count; k++) {
            addChild(prelude, stmts->children[k]);
            stmts->children[k] = NULL;
        }
        freeAST(stmts);
    }
}

AST *block(Parser *parser) {
    AST *decl = declarations(parser, false); // Pass parser
    AST *comp_stmt = compoundStatement(parser); // Pass parser
    if (decl && comp_stmt && comp_stmt->type == AST_COMPOUND) {
        AST *prelude = newASTNode(AST_COMPOUND, NULL);
        moveAddressInitializers(decl, prelude);
        if (prelude->child_count > 0) {
            /* The assignments run first, in declaration order. */
            int n = prelude->child_count;
            int old = comp_stmt->child_count;
            for (int k = 0; k < old; k++) addChild(prelude, comp_stmt->children[k]);
            free(comp_stmt->children);
            comp_stmt->children = prelude->children;
            comp_stmt->child_count = prelude->child_count;
            comp_stmt->child_capacity = prelude->child_capacity;
            astTakeDepth(comp_stmt, prelude);
            for (int k = 0; k < comp_stmt->child_count; k++) comp_stmt->children[k]->parent = comp_stmt;
            prelude->children = NULL;
            prelude->child_count = prelude->child_capacity = 0;
            (void)n;
        }
        freeAST(prelude);
    }
    AST *node = newASTNode(AST_BLOCK, NULL);
    addChild(node, decl);
    addChild(node, comp_stmt);
    // node->is_global_scope is set by the caller (buildProgramAST or proc/func declaration)
    return node;
}

static bool tokenTerminatesStatement(TokenType type) {
    switch (type) {
        case TOKEN_SEMICOLON:
        case TOKEN_END:
        case TOKEN_ELSE:
        case TOKEN_EXCEPT:
        case TOKEN_FINALLY:
        case TOKEN_UNTIL:
        case TOKEN_EOF:
        case TOKEN_PERIOD:
            return true;
        default:
            return false;
    }
}

/* How a forward or interface declaration, or its record, has the routine `name`; NULL for one that is new. */
static AST *earlierHeader(Parser *parser, const char *name) {
    char key[MAX_SYMBOL_LENGTH * 2 + 2];
    Symbol *symbol = NULL;
    if (parser->current_unit_name_context) {
        snprintf(key, sizeof(key), "%s.%s", parser->current_unit_name_context, name);
        toLowerString(key);
        symbol = hashTableLookup(current_procedure_table, key);
    }
    if (!symbol) {
        snprintf(key, sizeof(key), "%s", name);
        toLowerString(key);
        symbol = hashTableLookup(current_procedure_table, key);
    }
    if (!symbol || symbol->is_alias || symbol->is_defined || !symbol->type_def || symbol->type_def == (AST *)0x1) return NULL;
    return symbol->type_def;
}

/* `function Area;` may head the body of a routine whose parameters and result an earlier declaration names. */
static bool takeEarlierHeader(Parser *parser, AST *routine) {
    AST *header = earlierHeader(parser, routine->token->value);
    if (!header || header->type != routine->type) return false;
    for (int i = 0; i < header->child_count; i++) {
        AST *parameter = copyAST(header->children[i]);
        if (!parameter) pascalParseStop();
        if (parameter->left) { /* its default value stays with the header */
            freeAST(parameter->left);
            parameter->left = NULL;
        }
        for (int k = 0; parser->file && k < parameter->child_count; k++) {
            Token *token = parameter->children[k] ? parameter->children[k]->token : NULL;
            if (!token || !token->value) continue;
            /* As if it stood here. */
            usePlainName(token);
            const Name *name = nameHere(parser, token->value);
            if (name) nameToken(token, name->internal);
            declareName(parser, token, NAMES_VALUE);
        }
        addChild(routine, parameter);
    }
    if (routine->type == AST_FUNCTION_DECL && header->right) {
        setRight(routine, copyAST(header->right));
        routine->var_type = header->var_type;
    }
    return true;
}

AST *procedureDeclaration(Parser *parser, bool in_interface) {
    eat(parser, TOKEN_PROCEDURE);
    Token *copiedProcNameToken = parseQualifiedRoutineName(parser, "Expected procedure name after PROCEDURE");
    if (!copiedProcNameToken) {
        return newASTNode(AST_NOOP, NULL);
    }
    AST *node = newASTNode(AST_PROCEDURE_DECL, copiedProcNameToken);
    node->is_forward_decl = in_interface;
    enterRoutine(parser);
    // freeToken(copiedProcNameToken); // Already handled if newASTNode copies

    // *** ADD DIAGNOSTIC PRINT HERE ***
    #ifdef DEBUG
    if (parser->current_token) {
        fprintf(stderr, "[DEBUG PROC_DECL_ENTRY] After eating proc name '%s', current_token is: Type=%s ('%s'), Value='%s' at Line %d, Col %d\n",
                node->token->value, // Name of the procedure we just parsed
                tokenTypeToString(parser->current_token->type),
                parser->current_token->type == TOKEN_LPAREN ? "LPAREN" : "NOT LPAREN",
                parser->current_token->value ? parser->current_token->value : "NULL",
                parser->current_token->line,
                parser->current_token->column);
    } else {
        fprintf(stderr, "[DEBUG PROC_DECL_ENTRY] After eating proc name '%s', current_token is NULL\n", node->token->value);
    }
    #endif
    // *** END DIAGNOSTIC PRINT ***

    AST *params = NULL;
    // This condition now becomes critical to observe with the diagnostic print above
    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
        #ifdef DEBUG
        fprintf(stderr, "[DEBUG PROC_DECL_PARAMS] Detected LPAREN, entering parameter parsing for '%s'.\n", node->token->value);
        #endif
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token->type != TOKEN_RPAREN) {
            params = paramList(parser);
        }
        if (parser->current_token && parser->current_token->type == TOKEN_RPAREN) { // Check token existence
             eat(parser, TOKEN_RPAREN);
        } else {
             char err_msg[128];
             snprintf(err_msg, sizeof(err_msg), "Expected ')' to close parameter list for procedure '%s', got %s", pscalPlainName(node->token->value), parser->current_token ? tokenTypeToString(parser->current_token->type) : "EOF");
             errorParserHere(parser, err_msg);
             // If errorParser() could return (e.g., if EXIT_FAILURE_HANDLER is suppressed),
             // the following cleanup would be executed.
             if(params) { // Conditionally free params
                 freeAST(params);
             }
             freeAST(node); // Always free node in this error path
             return NULL;  // Always return NULL in this error path
        }
    } else {
        #ifdef DEBUG
        // This block will execute if the LPAREN for parameters was not found or type was wrong
        fprintf(stderr, "[DEBUG PROC_DECL_PARAMS] No LPAREN detected after proc name '%s', skipping parameter parsing. Current token type: %s\n",
                node->token->value,
                parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN");
        #endif
    }

    // ... (Attach params to node) ...
    if (params) {
        if (params->child_count > 0) {
            node->children = params->children;
            node->child_count = params->child_count;
            node->child_capacity = params->child_capacity;
            astTakeDepth(node, params);
            for(int i=0; i < node->child_count; i++) {
                if(node->children[i]) node->children[i]->parent = node;
            }
            params->children = NULL;
            params->child_count = 0;
        }
        freeAST(params);
    }

    if (!in_interface && node->child_count == 0) takeEarlierHeader(parser, node);

    HashTable *outer_table = current_procedure_table;
    HashTable *my_table = NULL;

#ifdef DEBUG
    fprintf(stderr, "[DEBUG PROC_DECL_BODY] Expecting SEMICOLON after header for '%s'. Current token: Type=%s, Value='%s'\n",
            node->token->value,
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
            parser->current_token && parser->current_token->value ? parser->current_token->value : "NULL");
#endif
    eat(parser, TOKEN_SEMICOLON);

    if (parser->current_token && parser->current_token->type == TOKEN_INLINE) {
        node->is_inline = true;
        eat(parser, TOKEN_INLINE);
        eat(parser, TOKEN_SEMICOLON);
    }

    if (parser->current_token && parser->current_token->type == TOKEN_FORWARD) {
        node->is_forward_decl = true;
        eat(parser, TOKEN_FORWARD);
        if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
            errorParser(parser, "Expected ';' after FORWARD directive");
        }
        eat(parser, TOKEN_SEMICOLON);
    }

    if (!node->is_forward_decl) {
        my_table = pushProcedureTable();
        AST *saved_routine = parser->current_routine;
        parser->current_routine = node;
        int outer_constants = compilerConstantsEnterRoutine();
        AST *local_declarations = declarations(parser, false);
        AST *blockNode = newASTNode(AST_BLOCK, NULL);
        addChild(blockNode, local_declarations);
        blockNode->is_global_scope = false;
        setRight(node, blockNode);
        AST *compound_body = compoundStatement(parser);
        addChild(blockNode, compound_body);
        compilerConstantsLeaveRoutine(outer_constants);
        parser->current_routine = saved_routine;
        node->symbol_table = (Symbol*)my_table;
        popProcedureTable(false);
    }
    leaveRoutine(parser);
    addProcedure(parser, node, parser->current_unit_name_context, outer_table);
    if (copiedProcNameToken)
        freeToken(copiedProcNameToken);

    return node;
}

// constDeclaration: Calls expression or parseArrayInitializer
// In src/Pascal/parser.c

// src/Pascal/parser.c

static bool pascalInitHoldsRecord(AST *init) {
    if (!init || astNoRoomFor(init)) return false;
    if (init->type == AST_RECORD_LITERAL) return true;
    if (init->type != AST_ARRAY_LITERAL) return false;
    for (int i = 0; i < init->child_count; i++) {
        if (pascalInitHoldsRecord(init->children[i])) return true;
    }
    return false;
}

/* A declared type whose initial value is one value, so `= (...)` is just a
 * parenthesized expression: `chars: ShortString = ('0123');`. */
static bool typeIsScalarForInitializer(AST *type_node) {
    if (!type_node) return false;
    AST *t = type_node;
    for (int guard = 0; t && t->type == AST_TYPE_REFERENCE && guard < 16; guard++) {
        AST *next = t->right ? t->right : (t->token ? lookupType(t->token->value) : NULL);
        if (!next || next == t) break;
        t = next;
    }
    if (!t) return false;
    if (t->type == AST_TYPE_DECL && t->left) t = t->left;
    /* A set's value is a set expression in brackets, so parentheses around
     * one are grouping: `cs: TCommandSet = ([0..255] - [cmZoom]);`. (A set
     * type's node is an array type marked TYPE_SET.) */
    if (t->var_type == TYPE_SET) return true;
    if (t->type == AST_ARRAY_TYPE || t->type == AST_RECORD_TYPE) return false;
    switch (t->var_type) {
        case TYPE_ARRAY: case TYPE_RECORD: case TYPE_UNKNOWN: case TYPE_VOID:
            return false;
        default:
            return true;
    }
}

/* At '(' of an initializer: true when it opens a record constant,
 * `(name: value; ...)`, rather than an array's `(a, b, ...)`. */
static bool initializerIsRecordConstant(Parser *parser) {
    if (!parser || !parser->current_token || parser->current_token->type != TOKEN_LPAREN) {
        return false;
    }
    Lexer saved = *(parser->lexer);
    Token *first = getNextToken(parser->lexer);
    Token *second = first ? getNextToken(parser->lexer) : NULL;
    *(parser->lexer) = saved;
    bool result = first && second &&
                  (first->type == TOKEN_IDENTIFIER || (first->value && isalpha((unsigned char)first->value[0]))) &&
                  second->type == TOKEN_COLON;
    if (first) freeToken(first);
    if (second) freeToken(second);
    return result;
}

/* At '(' of an untyped constant: true when the parentheses hold a list,
 * `(1, 2, 3)`; false for a parenthesised expression, `(1 shl 1) or 2`. */
static bool parenthesesHoldListOf(Parser *parser, bool colonCounts) {
    if (!parser || !parser->current_token || parser->current_token->type != TOKEN_LPAREN) {
        return false;
    }
    {
        /* `()`: an empty list. */
        Token *next = peekToken(parser);
        bool empty = next && next->type == TOKEN_RPAREN;
        if (next) freeToken(next);
        if (empty) return true;
    }
    Lexer saved = *(parser->lexer);
    int depth = 1;
    bool list = false;
    for (int guard = 0; guard < 100000 && depth > 0; guard++) {
        Token *t = getNextToken(parser->lexer);
        if (!t) break;
        TokenType tt = t->type;
        freeToken(t);
        if (tt == TOKEN_EOF) break;
        if (tt == TOKEN_LPAREN || tt == TOKEN_LBRACKET) depth++;
        else if (tt == TOKEN_RPAREN || tt == TOKEN_RBRACKET) depth--;
        else if (depth == 1 && (tt == TOKEN_COMMA || (colonCounts && tt == TOKEN_COLON))) { list = true; break; }
    }
    *(parser->lexer) = saved;
    return list;
}

/* A list or record literal: a top-level comma or colon. */
static bool parenthesesHoldList(Parser *parser) {
    return parenthesesHoldListOf(parser, true);
}

/* A row of an array initializer: `()` or a top-level comma. `(a: 1; b: 2)`
 * is a record element and `(1)` a parenthesised value, both expressions. */
static bool parenthesesHoldRow(Parser *parser) {
    return parenthesesHoldListOf(parser, false);
}

/* True when the source assigns name: `name :=`, `name[i] :=`,
 * `name.f :=`, or Inc/Dec(name...). A word match, so a comment or another
 * scope's name of the same spelling can also count (harmless: the typed
 * constant then becomes a variable with the same initial value). */
static bool pascalNameWrittenInSource(const char *text, const char *name) {
    if (!text || !name || !*name) return false;
    size_t n = strlen(name);
    for (const char *p = text; *p; p++) {
        if (strncasecmp(p, name, n) != 0) continue;
        if (p != text && (isalnum((unsigned char)p[-1]) || p[-1] == '_')) continue;
        const char *q = p + n;
        if (isalnum((unsigned char)*q) || *q == '_') continue;
        /* Inc(name / Dec(name */
        const char *b = p;
        while (b > text && isspace((unsigned char)b[-1])) b--;
        if (b > text && b[-1] == '(') {
            const char *e = b - 1;
            while (e > text && isspace((unsigned char)e[-1])) e--;
            if (e - text >= 3 && (strncasecmp(e - 3, "inc", 3) == 0 || strncasecmp(e - 3, "dec", 3) == 0) &&
                (e - 3 == text || !(isalnum((unsigned char)e[-4]) || e[-4] == '_'))) {
                return true;
            }
        }
        for (;;) {
            while (isspace((unsigned char)*q)) q++;
            if (*q == '[') {
                int depth = 0;
                for (; *q; q++) {
                    if (*q == '[') depth++;
                    else if (*q == ']' && --depth == 0) { q++; break; }
                }
                continue;
            }
            if (*q == '.' && q[1] != '.') {
                q++;
                while (isspace((unsigned char)*q)) q++;
                while (isalnum((unsigned char)*q) || *q == '_') q++;
                continue;
            }
            if (*q == '^') { q++; continue; }
            break;
        }
        if (q[0] == ':' && q[1] == '=') return true;
    }
    return false;
}

/* A typed constant that the program changes; a unit's may be changed by a file that uses it. */
static bool constantIsWritten(Parser *parser, const char *name) {
    const char *plain = pscalPlainName(name);
    if (!parser->in_interface) return parser->lexer && pascalNameWrittenInSource(parser->lexer->text, plain);
    for (const PascalFile *file = gFiles; file; file = file->next) {
        if (pascalNameWrittenInSource(file->text, plain)) return true;
    }
    return false;
}

AST *constDeclaration(Parser *parser) {
#ifdef DEBUG
    if (parser && parser->current_token) {
        fprintf(stderr, "[DEBUG %s] ENTER. Current token: %s ('%s') at L%d C%d\n", __func__,
                tokenTypeToString(parser->current_token->type),
                parser->current_token->value ? parser->current_token->value : "NULL_VAL",
                parser->current_token->line, parser->current_token->column);
    } else {
        fprintf(stderr, "[DEBUG %s] ENTER. Parser or current_token is NULL.\n", __func__);
    }
#endif

    if (!parser || !parser->current_token) {
        return NULL;
    }

    Token *cn = copyToken(parser->current_token); // Keep this copy of the const name token
    if (!cn) {
        errorParser(parser, "Failed to copy constant name token");
        return NULL;
    }
    eat(parser, TOKEN_IDENTIFIER); // Use the MACRO 'eat'

    AST *type_node = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_COLON) {
        eat(parser, TOKEN_COLON);
        type_node = typeSpecifier(parser, 0);
        if (!type_node || type_node->type == AST_NOOP) {
            errorParser(parser, "Invalid type specification for constant");
            freeToken(cn);
            if (type_node) freeAST(type_node);
            return NULL;
        }
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_EQUAL) {
        errorParser(parser, "Expected '=' after constant name");
        freeToken(cn); // Free 'cn' before returning on error
        if (type_node) freeAST(type_node);
        return NULL;
    }
    eat(parser, TOKEN_EQUAL); // Use the MACRO 'eat'

    AST *val_node = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
        !initializerIsRecordConstant(parser) && !typeIsScalarForInitializer(type_node) &&
        (type_node || parenthesesHoldList(parser))) {
        val_node = parseArrayInitializer(parser);
    } else {
        val_node = expression(parser);
    }
    if (!val_node || val_node->type == AST_NOOP) {
        errorParser(parser, "Invalid constant value expression");
        freeToken(cn);
        if (type_node) freeAST(type_node);
        if (val_node) freeAST(val_node);
        return NULL;
    }

    /* Not before its value has been read: `const Max = Max - 1` has the outer one in it. */
    declareName(parser, cn, NAMES_VALUE);

    if (type_node && (pascalInitHoldsRecord(val_node) || val_node->type == AST_SET ||
                      type_node->var_type == TYPE_SET ||
                      /* const P: PChar = 'text' points at its text: storage,
                       * as a pointer constant is in Free Pascal. */
                      type_node->var_type == TYPE_POINTER ||
                      (!parser->current_routine && constantIsWritten(parser, cn->value)))) {
        /* A typed constant of a record type (or an array of records) or of a
         * set type is, as in Free Pascal, a variable with an initial value.
         * So is a typed constant outside a routine that the program writes:
         * Free Pascal allows that ({$J+}, its default), and a write used to
         * be dropped while reads kept the declared value. */
        if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
            errorParser(parser, "Expected ';' after constant declaration");
            freeToken(cn);
            freeAST(type_node);
            freeAST(val_node);
            return NULL;
        }
        eat(parser, TOKEN_SEMICOLON);
        AST *var_decl = newASTNode(AST_VAR_DECL, NULL);
        AST *name = newASTNode(AST_VARIABLE, cn);
        freeToken(cn);
        addChild(var_decl, name);
        setRight(var_decl, type_node);
        setLeft(var_decl, val_node);
        var_decl->var_type = type_node->var_type;
        return var_decl;
    }

    Value const_eval_result = evaluateTypedConstant(val_node, type_node);

    // BUG WAS HERE: Do NOT freeToken(cn) here. It is used below.

    AST *node = newASTNode(AST_CONST_DECL, cn); // newASTNode makes its own deep copy of 'cn' for node->token
    if (!node) {
        errorParser(parser, "Failed to create AST node for constant declaration");
        freeValue(&const_eval_result);
        freeAST(val_node);
        freeToken(cn); // Free 'cn' before returning on error
        if (type_node) freeAST(type_node);
        return NULL;
    }
    setLeft(node, val_node);
    if (type_node) {
        setRight(node, type_node);
        if (type_node->var_type != TYPE_UNKNOWN && type_node->var_type != TYPE_VOID) {
            setTypeAST(node, type_node->var_type);
        }
    }

    if (type_node && type_node->var_type == TYPE_ARRAY && isPascalStringType(VALUE_TYPE(const_eval_result))) {
        /* `K: array[1..4] of Char = 'wxyz'` is no string: the compiler makes the array. */
    } else if (VALUE_TYPE(const_eval_result) != TYPE_VOID && VALUE_TYPE(const_eval_result) != TYPE_UNKNOWN) {
        // Use cn->value and cn->line, as 'cn' is still valid.
        addCompilerConstant(cn->value, &const_eval_result, cn->line);
        /* An Extended takes more digits from it. A routine's own constant is found in the routine. */
        if (!type_node && !parser->current_routine && isRealType(VALUE_TYPE(const_eval_result))) {
            setCompilerConstantText(cn->value, val_node);
        }
#ifdef DEBUG
        Value* check_val = findCompilerConstant(cn->value);
        if (check_val) {
            fprintf(stderr, "[DEBUG PARSER constDecl] VERIFY ADD: Found '%s' immediately. Type: %s\n", cn->value, varTypeToString(VALUE_TYPE(*check_val)));
        } else {
            fprintf(stderr, "[DEBUG PARSER constDecl] VERIFY ADD: FAILED to find '%s' immediately after add!\n", cn->value);
        }
#endif
        if (!type_node) {
            setTypeAST(node, VALUE_TYPE(const_eval_result));
        }
    } else if (!type_node) {
#ifdef DEBUG
        // Use cn->value and cn->line, as 'cn' is still valid.
        fprintf(stderr, "[DEBUG %s] Parser Info: Constant '%s' value is non-literal or could not be folded by parser at line %d.\n",
                __func__, cn->value, cn->line);
#endif
        if (val_node->var_type != TYPE_UNKNOWN && val_node->var_type != TYPE_VOID) {
            setTypeAST(node, val_node->var_type);
        }
    }

    freeValue(&const_eval_result);

    // <<<< FIX: Move freeToken(cn) here, to the end of the function >>>>
    // Now that newASTNode has made its copy for node->token, and addCompilerConstant/logging
    // have used the original 'cn' and its members, we can free the 'cn' copy.
    freeToken(cn);
    cn = NULL; // Defensive: prevent accidental use of dangling cn later in this function

    if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
        errorParser(parser, "Expected ';' after constant declaration");
        freeAST(node); // This will free node->token (the copy of cn) and node->left (val_node)
        // 'cn' was already freed or nulled out.
        return NULL;
    }
    eat(parser, TOKEN_SEMICOLON);

#ifdef DEBUG
    if (node && node->token) {
        fprintf(stderr, "[DEBUG %s] EXIT. Created AST_CONST_DECL for '%s'\n", __func__,
                node->token->value ? node->token->value : "NULL_VAL");
    } else {
        fprintf(stderr, "[DEBUG %s] EXIT. Node or node->token is NULL for AST_CONST_DECL.\n", __func__);
    }
#endif
    return node;
}

// typeSpecifier: Calls expression for string length
// Replace the existing typeSpecifier function with this one

/* `string` without {$H+} is string[255]. */
static void giveShortStringLength(AST *type) {
    Token *token = newToken(TOKEN_INTEGER_CONST, "255", type->token->line, type->token->column);
    AST *length = newASTNode(AST_NUMBER, token);
    freeToken(token);
    length->i_val = 255;
    setTypeAST(length, TYPE_INTEGER);
    setRight(type, length);
}

AST *typeSpecifier(Parser *parser, int allowAnonymous) {
    AST *node = NULL;
    refuseDeepNesting(parser);
    // *** Store the token TYPE and the initial token pointer at the start ***
    TokenType initialTokenType = parser->current_token ? parser->current_token->type : TOKEN_UNKNOWN;
    Token *initialToken = parser->current_token; // Store for potential use if needed (e.g., for RECORD, basic types)

    if (initialTokenType == TOKEN_UNKNOWN) {
        errorParser(parser, "Unexpected end of input in typeSpecifier");
        return NULL;
    }

    #ifdef DEBUG
    fprintf(stderr, "[DEBUG typeSpecifier] Entry: Token Type=%s, Value='%s'\n",
            tokenTypeToString(initialTokenType), initialToken->value ? initialToken->value : "NULL");
    #endif

    if (tokenCanStartSubrangeType(initialTokenType)) {
        node = parseSubrangeType(parser);
        if (!node) {
            return NULL;
        }
        return node;
    }

    /* `packed` and `bitpacked` change only how Free Pascal lays a record,
     * array, set or file out in memory, never a value: the type is the one
     * that follows. */
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value &&
        (tokenMatchesKeyword(initialToken, "packed") || tokenMatchesKeyword(initialToken, "bitpacked")) &&
        !lookupType(initialToken->value)) {
        Token *nextTok = peekToken(parser);
        bool layoutOnly = nextTok && (nextTok->type == TOKEN_RECORD || nextTok->type == TOKEN_ARRAY ||
                                      nextTok->type == TOKEN_SET ||
                                      (tokenTypeIsIdentifierLike(nextTok->type) && nextTok->value &&
                                       strcasecmp(nextTok->value, "file") == 0));
        if (nextTok) freeToken(nextTok);
        if (layoutOnly) {
            bool bitpacked = tokenMatchesKeyword(initialToken, "bitpacked");
            int packedLine = initialToken->line;   /* eat frees the token */
            eat(parser, initialTokenType);
            AST *packedType = typeSpecifier(parser, allowAnonymous);
            /* A packed record has no padding between its fields; in a
             * bitpacked record or array each ordinal field or element takes
             * only its bits (SizeOf, FillChar, typed files; utils.c's
             * pascalRecordTypePack and pascalArrayTypeIsBitpacked read these
             * spellings). A packed array is laid out as an unpacked one, as
             * Free Pascal's is. */
            const char *spelling = NULL;
            if (packedType && packedType->type == AST_RECORD_TYPE) {
                spelling = bitpacked ? "bitpacked record" : "packed record";
            } else if (packedType && packedType->type == AST_ARRAY_TYPE && bitpacked) {
                spelling = "bitpacked array";
            }
            if (spelling && packedType->token) {
                free(packedType->token->value);
                packedType->token->value = strdup(spelling);
                packedType->token->length = strlen(spelling);
            } else if (spelling) {
                packedType->token = newToken(TOKEN_ARRAY, spelling, packedLine, 0);
            }
            return packedType;
        }
    }

    /* Free Pascal's other names for types this compiler has, unless the
     * program declares a type of that name: AnsiString is `string`, DWord
     * is LongWord, PtrInt is a 64-bit integer on a 64-bit target, and so on.
     * ShortString is `string[255]`. */
    bool shortString = false;
    /* Plain `string` is a ShortString unless {$H+} (or Delphi mode) is on,
     * as in Free Pascal: string[255]. */
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value &&
        strcasecmp(initialToken->value, "string") == 0 &&
        parser->lexer && !parser->lexer->long_strings) {
        shortString = true;
    }
    /* Free Pascal's predefined typed pointers (System's PBoolean = ^Boolean,
     * PInteger, PDouble...), unless the program declares the name. PChar
     * and PAnsiChar are not here: theirs is C-string meaning. */
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value &&
        (initialToken->value[0] == 'p' || initialToken->value[0] == 'P') &&
        !lookupType(initialToken->value)) {
        static const char *const kFpcPointerTypes[][2] = {
            {"pboolean", "boolean"},   {"pbyte", "byte"},         {"pshortint", "shortint"},
            {"psmallint", "smallint"}, {"pword", "word"},         {"pinteger", "integer"},
            {"plongint", "longint"},   {"plongword", "longword"}, {"pcardinal", "cardinal"},
            {"pdword", "longword"},    {"pint64", "int64"},       {"pqword", "qword"},
            {"puint64", "uint64"},     {"psingle", "single"},     {"pdouble", "double"},
            {"preal", "real"},         {"pextended", "extended"}, {"pnativeint", "int64"},
            {"pnativeuint", "uint64"}, {"pptrint", "int64"},      {"pptruint", "uint64"},
            {"psizeint", "int64"},     {"psizeuint", "uint64"},
            {"pint8", "shortint"},     {"puint8", "byte"},        {"pint16", "smallint"},
            {"puint16", "word"},       {"pint32", "longint"},     {"puint32", "longword"},
            /* A PChar is ^Char; what makes it a C string (the run of
             * characters to a #0) is in the VM's pointer operations and the
             * Str* routines, and in PChar(s). */
            {"pchar", "char"},         {"pansichar", "char"},
            /* PPChar = ^PChar: the base is built below. */
            {"ppchar", "char"},        {"ppansichar", "char"},
        };
        for (size_t i = 0; i < sizeof(kFpcPointerTypes) / sizeof(kFpcPointerTypes[0]); i++) {
            if (strcasecmp(initialToken->value, kFpcPointerTypes[i][0]) != 0) continue;
            Token *baseTok = newToken(TOKEN_IDENTIFIER, kFpcPointerTypes[i][1], initialToken->line,
                                      initialToken->column);
            AST *baseNode = newASTNode(AST_VARIABLE, baseTok);
            freeToken(baseTok);
            AST *known = lookupType(kFpcPointerTypes[i][1]);
            setTypeAST(baseNode, known ? known->var_type : TYPE_VOID);
            bool pointerToPChar = strncasecmp(initialToken->value, "pp", 2) == 0;
            eat(parser, initialTokenType);
            AST *ptrNode = newASTNode(AST_POINTER_TYPE, NULL);
            setRight(ptrNode, baseNode);
            setTypeAST(ptrNode, TYPE_POINTER);
            if (pointerToPChar) {
                AST *outer = newASTNode(AST_POINTER_TYPE, NULL);
                setRight(outer, ptrNode);
                setTypeAST(outer, TYPE_POINTER);
                return outer;
            }
            return ptrNode;
        }
    }
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value &&
        !lookupType(initialToken->value)) {
        static const char *const kFpcTypeAliases[][2] = {
            {"ansistring", "string"},   {"rawbytestring", "string"},
            {"utf8string", "string"},   {"shortstring", "string"},
            {"widestring", "unicodestring"},
            {"ansichar", "char"},       {"dword", "longword"},
            {"ptrint", "int64"},        {"sizeint", "int64"},
            {"nativeint", "int64"},     {"ptruint", "uint64"},
            {"sizeuint", "uint64"},     {"nativeuint", "uint64"},
            {"tthreadid", "uint64"},    {"trtlcriticalsection", "longint"},
            /* System's: Comp is Int64 and ValReal Double on Free Pascal's
             * 64-bit ARM targets; THandle is a cint on Unix. */
            {"comp", "int64"},          {"codepointer", "pointer"},
            {"valreal", "double"},      {"unicodechar", "widechar"},
            {"thandle", "longint"},     {"tdatetime", "double"},
        };
        for (size_t i = 0; i < sizeof(kFpcTypeAliases) / sizeof(kFpcTypeAliases[0]); i++) {
            if (strcasecmp(initialToken->value, kFpcTypeAliases[i][0]) != 0) continue;
            shortString = (i == 3);
            char *plain = strdup(kFpcTypeAliases[i][1]);
            if (!plain) { pascalParseStop(); }
            free(initialToken->value);
            initialToken->value = plain;
            initialToken->length = strlen(plain);
            if (strcmp(plain, "pointer") == 0) {
                initialToken->type = TOKEN_POINTER;
                initialTokenType = TOKEN_POINTER;
            }
            break;
        }
    }

    if (tokenTypeIsIdentifierLike(initialTokenType)) {
        Token *nextTok = peekToken(parser);
        bool isSubrange = (nextTok && nextTok->type == TOKEN_DOTDOT);
        /* Low(T)..High(T), Ord('a')..Ord('z'): a bound that is a constant
         * function's call. */
        if (!isSubrange && nextTok && nextTok->type == TOKEN_LPAREN && initialToken->value &&
            !lookupType(initialToken->value) &&
            (strcasecmp(initialToken->value, "low") == 0 || strcasecmp(initialToken->value, "high") == 0 ||
             strcasecmp(initialToken->value, "ord") == 0 || strcasecmp(initialToken->value, "chr") == 0 ||
             strcasecmp(initialToken->value, "succ") == 0 || strcasecmp(initialToken->value, "pred") == 0)) {
            isSubrange = true;
        }
        if (nextTok) {
            freeToken(nextTok);
        }
        if (isSubrange) {
            node = parseSubrangeType(parser);
            if (!node) {
                return NULL;
            }
            return node;
        }
    }

    // --- Check based on the initial token's type ---
    if (initialTokenType == TOKEN_LPAREN) {
        /* An anonymous enumeration, `var c: (Red, Green)` or `set of (A, B)`:
         * a type of its own under a name no program can write. */
        static PSCAL_THREAD_LOCAL unsigned anonEnumCounter = 0;
        char anonName[48];
        snprintf(anonName, sizeof(anonName), "__enum%u", ++anonEnumCounter);
        Token *t = newToken(TOKEN_IDENTIFIER, anonName, initialToken->line, initialToken->column);
        AST *enumNode = parseEnumDefinition(parser, t);
        if (!enumNode) {
            freeToken(t);
            return NULL;
        }
        insertType(anonName, enumNode);
        AST *ref = newASTNode(AST_TYPE_REFERENCE, t);
        freeToken(t);
        setTypeAST(ref, TYPE_ENUM);
        ref->right = enumNode;
        return ref;
    }

    if (initialTokenType == TOKEN_CARET) {
        #ifdef DEBUG
        fprintf(stderr, "[DEBUG typeSpecifier] Detected CARET (^), parsing pointer type...\n");
        #endif
        node = parsePointerType(parser); // This consumes ^ and the base type identifier
        if (!node) {
            return NULL; // Error already reported by parsePointerType
        }
        // *** Pointer type successfully parsed, RETURN IMMEDIATELY ***
        return node;

    } else if (initialTokenType == TOKEN_POINTER) {
        AST *pointerNode = newASTNode(AST_POINTER_TYPE, initialToken);
        eat(parser, TOKEN_POINTER);
        setTypeAST(pointerNode, TYPE_POINTER);
        return pointerNode;

    } else if (initialTokenType == TOKEN_RECORD) {
        // Use the initialToken captured at the start
        node = newASTNode(AST_RECORD_TYPE, initialToken);
        eat(parser, TOKEN_RECORD); // Consume the RECORD keyword itself
        int recordSlotCursor = 0;

        parser->record_depth++;
        bool members_read = parseRecordMembers(parser, node, TOKEN_END, &recordSlotCursor);
        parser->record_depth--;
        if (!members_read) {
            freeAST(node);
            return NULL;
        }
        recordDuplicateMembers(node);

        if (!parser->current_token || parser->current_token->type != TOKEN_END) {
            errorParser(parser, "Expected END for record");
            freeAST(node);
            return NULL;
        }
        eat(parser, TOKEN_END);
        setTypeAST(node, TYPE_RECORD);
        node->i_val = recordSlotCursor;
        if (pscalLexerPackRecords() > 0 && node->token) {
            /* {$packrecords N}: fields aligned to at most N bytes */
            char spelled[32];
            snprintf(spelled, sizeof(spelled), "record/%d", pscalLexerPackRecords());
            free(node->token->value);
            node->token->value = strdup(spelled);
            node->token->length = strlen(spelled);   /* copyToken copies length bytes */
        }
        // Flow continues to the end, return node

    } else if (initialTokenType == TOKEN_INTERFACE) {
        node = parseInterfaceType(parser);
        if (!node) {
            return NULL;
        }
        setTypeAST(node, TYPE_INTERFACE);

    } else if (initialTokenType == TOKEN_ARRAY) {
        // ARRAY logic (parseArrayType consumes tokens)
        node = parseArrayType(parser);
        if(node) setTypeAST(node, TYPE_ARRAY);
        // Flow continues to the end, return node

    } else if (initialTokenType == TOKEN_SET) {
        // SET logic (eats SET, OF, base type)
         eat(parser, TOKEN_SET);
         if (!parser->current_token || parser->current_token->type != TOKEN_OF) { errorParser(parser, "Expected 'of' after 'set'"); return NULL; }
         eat(parser, TOKEN_OF);
         AST *baseTypeNode = typeSpecifier(parser, 1);
         if (!baseTypeNode || baseTypeNode->type == AST_NOOP) { errorParser(parser, "Invalid base type specified for set"); return NULL; }
         VarType baseVarType = baseTypeNode->var_type;
         bool isOrdinal = (baseVarType == TYPE_INTEGER || baseVarType == TYPE_CHAR || baseVarType == TYPE_BOOLEAN || baseVarType == TYPE_ENUM || baseVarType == TYPE_BYTE || baseVarType == TYPE_WORD);
         if (!isOrdinal) { errorParser(parser, "Set base type must be an ordinal type"); freeAST(baseTypeNode); return NULL; }
         node = newASTNode(AST_ARRAY_TYPE, NULL); // Reusing ARRAY_TYPE structure
         setTypeAST(node, TYPE_SET);
         setRight(node, baseTypeNode);
        // Flow continues to the end, return node

    } else if (initialTokenType == TOKEN_FUNCTION || initialTokenType == TOKEN_PROCEDURE) {
        // Procedure/function pointer type: function '(' [named params] ')' ':' returnType | procedure '(' [named params] ')'
        int isFunction = (initialTokenType == TOKEN_FUNCTION);
        Token* kwTok = copyToken(initialToken);
        eat(parser, initialTokenType);

        // Parse optional parameter types list
        AST* paramsList = NULL;
        if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
            eat(parser, TOKEN_LPAREN);
            paramsList = newASTNode(AST_LIST, NULL);
            bool sawTypeDefault = false;
            while (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                bool byRef = false;
                bool isConst = false;
                bool sawModifier = false;
                bool untypedParam = false;

                while (parser->current_token) {
                    bool isVarModifier = parser->current_token->type == TOKEN_VAR;
                    bool isConstModifier = parser->current_token->type == TOKEN_CONST;
                    bool isOutModifier = parser->current_token->type == TOKEN_IDENTIFIER &&
                                         tokenMatchesKeyword(parser->current_token, "out");
                    if (!(isVarModifier || isConstModifier || isOutModifier)) {
                        break;
                    }

                    if (isVarModifier || isOutModifier) {
                        byRef = true;
                    }
                    if (isConstModifier) {
                        isConst = true;
                    }
                    sawModifier = true;
                    eat(parser, parser->current_token->type);
                }

                AST* paramDecl = newASTNode(AST_VAR_DECL, NULL);
                if (!paramDecl) {
                    if (kwTok) freeToken(kwTok);
                    freeAST(paramsList);
                    return NULL;
                }

                /* `a, b: Integer`: several names sharing a type, each made its
                 * own parameter below (an identifier before a comma that names
                 * no type starts such a list; `procedure(Integer, Integer)`
                 * lists bare types). */
                AST* extraNames = NULL;
                if (tokenIsIdentifierLike(parser->current_token) && parser->current_token->value &&
                    !lookupType(parser->current_token->value) &&
                    lookupBuiltinPascalTypeName(parser->current_token->value) == TYPE_VOID) {
                    Token* nextTok = peekToken(parser);
                    bool nameList = (nextTok && nextTok->type == TOKEN_COMMA);
                    if (nextTok) freeToken(nextTok);
                    if (nameList) {
                        addChild(paramDecl, newASTNode(AST_VARIABLE, parser->current_token));
                        eat(parser, parser->current_token->type);
                        extraNames = newASTNode(AST_LIST, NULL);
                        while (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
                            eat(parser, TOKEN_COMMA);
                            if (!tokenIsIdentifierLike(parser->current_token)) {
                                errorParser(parser, "Expected a parameter name after ','");
                                freeAST(extraNames); freeAST(paramDecl); freeAST(paramsList);
                                if (kwTok) freeToken(kwTok);
                                return NULL;
                            }
                            addChild(extraNames, newASTNode(AST_VARIABLE, parser->current_token));
                            eat(parser, parser->current_token->type);
                        }
                        if (sawModifier && parser->current_token &&
                            (parser->current_token->type == TOKEN_SEMICOLON ||
                             parser->current_token->type == TOKEN_RPAREN)) {
                            untypedParam = true;   /* `var a, b`: untyped */
                        } else if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
                            errorParser(parser, "Expected ':' after parameter names");
                            freeAST(extraNames); freeAST(paramDecl); freeAST(paramsList);
                            if (kwTok) freeToken(kwTok);
                            return NULL;
                        }
                        if (!untypedParam) eat(parser, TOKEN_COLON);
                    }
                }
                if (!extraNames && tokenIsIdentifierLike(parser->current_token)) {
                    Token* nextTok = peekToken(parser);
                    bool hasNameThenColon = (nextTok && nextTok->type == TOKEN_COLON);
                    bool untypedName = sawModifier && nextTok &&
                                       (nextTok->type == TOKEN_SEMICOLON || nextTok->type == TOKEN_RPAREN);
                    if (nextTok) freeToken(nextTok);
                    if (untypedName) {
                        addChild(paramDecl, newASTNode(AST_VARIABLE, parser->current_token));
                        eat(parser, parser->current_token->type);
                        untypedParam = true;
                    } else if (hasNameThenColon) {
                        AST* nameNode = newASTNode(AST_VARIABLE, parser->current_token);
                        if (!nameNode) {
                            freeAST(paramDecl);
                            if (kwTok) freeToken(kwTok);
                            freeAST(paramsList);
                            return NULL;
                        }
                        eat(parser, parser->current_token->type);
                        addChild(paramDecl, nameNode);
                        if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
                            errorParser(parser, "Expected ':' after parameter name");
                            freeAST(paramsList);
                            if (kwTok) freeToken(kwTok);
                            freeAST(paramDecl);
                            return NULL;
                        }
                        eat(parser, TOKEN_COLON);
                    }
                }

                /* An untyped parameter: a Pointer to the caller's variable,
                 * as in a routine's parameter list (paramList). */
                AST* paramType = NULL;
                if (untypedParam) {
                    Token *ptrTok = newToken(TOKEN_POINTER, "pointer", parser->current_token->line, 0);
                    paramType = newASTNode(AST_POINTER_TYPE, ptrTok);
                    freeToken(ptrTok);
                    setTypeAST(paramType, TYPE_POINTER);
                    byRef = false;
                } else {
                    paramType = typeSpecifier(parser, 1);
                }
                if (!paramType) {
                    if (extraNames) freeAST(extraNames);
                    freeAST(paramDecl);
                    freeAST(paramsList);
                    if (kwTok) freeToken(kwTok);
                    return NULL;
                }

                setRight(paramDecl, paramType);
                paramDecl->type_def = paramType;
                setTypeAST(paramDecl, paramType->var_type);
                paramDecl->by_ref = byRef ? 1 : 0;
                paramDecl->untyped_param = untypedParam;
                paramDecl->is_const_param = untypedParam && isConst;

                /* A default value, `level: Integer = 1`, under the same rules
                 * as a routine's; a call through a variable of this type that
                 * leaves the argument off gets a copy (pascalApplyProcTypeDefaults). */
                if (parser->current_token && parser->current_token->type == TOKEN_EQUAL) {
                    const char *problem = NULL;
                    if (byRef) {
                        problem = "A var or out parameter cannot have a default value";
                    } else if (extraNames && extraNames->child_count > 0) {
                        problem = "A default value belongs to one parameter; declare each parameter that has one on its own";
                    }
                    eat(parser, TOKEN_EQUAL);
                    AST *defaultNode = expression(parser);
                    if (!defaultNode || defaultNode->type == AST_NOOP) {
                        problem = "Expected a constant after '=' in parameter list";
                    } else if (!problem && defaultNode->type != AST_NIL) {
                        Value dv = evaluateCompileTimeValue(defaultNode);
                        if (dv.type == TYPE_VOID || dv.type == TYPE_UNKNOWN) {
                            problem = "A parameter's default value must be a constant";
                        }
                        freeValue(&dv);
                    }
                    if (problem) {
                        errorParser(parser, problem);
                        freeAST(defaultNode);
                        if (extraNames) freeAST(extraNames);
                        freeAST(paramDecl);
                        freeAST(paramsList);
                        if (kwTok) freeToken(kwTok);
                        return NULL;
                    }
                    setLeft(paramDecl, defaultNode);
                    sawTypeDefault = true;
                } else if (sawTypeDefault) {
                    errorParser(parser, "A parameter needs a default value, because a parameter before it has one");
                    if (extraNames) freeAST(extraNames);
                    freeAST(paramDecl);
                    freeAST(paramsList);
                    if (kwTok) freeToken(kwTok);
                    return NULL;
                }

                addChild(paramsList, paramDecl);
                for (int en = 0; extraNames && en < extraNames->child_count; en++) {
                    AST* more = newASTNode(AST_VAR_DECL, NULL);
                    AST* nameNode = extraNames->children[en];
                    extraNames->children[en] = NULL;
                    if (nameNode) { nameNode->parent = NULL; addChild(more, nameNode); }
                    AST* moreType = copyAST(paramType);
                    setRight(more, moreType);
                    more->type_def = moreType;
                    setTypeAST(more, paramType->var_type);
                    more->by_ref = byRef ? 1 : 0;
                    more->untyped_param = untypedParam;
                    more->is_const_param = untypedParam && isConst;
                    addChild(paramsList, more);
                }
                if (extraNames) { extraNames->child_count = 0; freeAST(extraNames); }

                if (!parser->current_token) {
                    errorParser(parser, "Expected ')' to close parameter type list");
                    if (kwTok) freeToken(kwTok);
                    freeAST(paramsList);
                    return NULL;
                }

                if (parser->current_token->type == TOKEN_COMMA ||
                    parser->current_token->type == TOKEN_SEMICOLON) {
                    eat(parser, parser->current_token->type);
                    continue;
                }

                if (parser->current_token->type == TOKEN_RPAREN) {
                    break;
                }

                errorParser(parser, "Expected ',', ';', or ')' after parameter type");
                if (kwTok) freeToken(kwTok);
                freeAST(paramsList);
                return NULL;
            }
            if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
                errorParser(parser, "Expected ')' to close parameter type list");
                if (kwTok) freeToken(kwTok);
                freeAST(paramsList);
                return NULL;
            }
            eat(parser, TOKEN_RPAREN);
        }

        AST* retType = NULL;
        if (isFunction) {
            if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
                errorParser(parser, "Expected ':' and return type for function type");
                if (kwTok) {
                    freeToken(kwTok);
                }
                freeAST(paramsList);
                return NULL;
            }
            eat(parser, TOKEN_COLON);
            retType = typeSpecifier(parser, 0);
            if (!retType) { if (kwTok) freeToken(kwTok); freeAST(paramsList); return NULL; }
        }

        /* `is nested`: a routine type whose values may be nested routines
         * that reach their enclosing frames. PSCAL's routine values carry
         * those frames (as closures) whenever a routine uses them, so the
         * type is the same. */
        if (parser->current_token && parser->current_token->type == TOKEN_IS) {
            Token *next = peekToken(parser);
            bool nested = next && next->value && strcasecmp(next->value, "nested") == 0;
            if (next) freeToken(next);
            if (nested) {
                eat(parser, TOKEN_IS);
                eat(parser, parser->current_token->type);
            }
        }
        AST* procType = newASTNode(AST_PROC_PTR_TYPE, kwTok);
        if (kwTok) freeToken(kwTok);
        if (paramsList) addChild(procType, paramsList);
        if (retType) setRight(procType, retType);
        setTypeAST(procType, TYPE_POINTER);
        return procType;

    } else if (tokenTypeIsIdentifierLike(initialTokenType)) {
        // IDENTIFIER logic for basic types, user types, string[N]
        // Use initialToken for newASTNode calls
        char *typeName = initialToken->value; // Use value from initialToken
        char *typeNameCopy = strdup(typeName);
        if (!typeNameCopy) { /* Malloc error */ pascalParseStop(); }

        if (strcasecmp(typeNameCopy, "string") == 0) {
            node = newASTNode(AST_VARIABLE, initialToken); // Use initialToken
            setTypeAST(node, TYPE_STRING);
            eat(parser, TOKEN_IDENTIFIER); // Consume 'string'
            // Parse optional fixed length
            if (parser->current_token && parser->current_token->type == TOKEN_LBRACKET) {
                 eat(parser, TOKEN_LBRACKET);
                 int line, column;
                 currentTokenPosition(parser, &line, &column);
                 AST *lengthNode = expression(parser);
                 if (!parser->current_token || parser->current_token->type != TOKEN_RBRACKET) errorParser(parser, "Expected ] after string length");
                 // The number itself: a constant's name may mean something else where the type is looked at later.
                 Value length = evaluateCompileTimeValue(lengthNode);
                 if (!isIntegerFamilyType(VALUE_TYPE(length)) || AS_INTEGER(length) < 1 || AS_INTEGER(length) > 255 || !becomeLiteral(lengthNode, &length)) {
                     errorParserAt(line, column, "the length of a string must be a constant from 1 to 255");
                 }
                 freeValue(&length);
                 eat(parser, TOKEN_RBRACKET);
                 setRight(node, lengthNode);
            } else if (shortString) {
                 giveShortStringLength(node);
            }
        } else if (strcasecmp(typeNameCopy, "textfile") == 0) {
            node = newASTNode(AST_VARIABLE, initialToken);
            setTypeAST(node, TYPE_FILE);
            eat(parser, TOKEN_IDENTIFIER);
        } else {
            VarType basicType = TYPE_VOID;
            // ... (checks for integer, real, char, etc.) ...
             basicType = lookupBuiltinPascalTypeName(typeNameCopy);

            if (basicType != TYPE_VOID) {
                node = newASTNode(AST_VARIABLE, initialToken); // Use initialToken
                setTypeAST(node, basicType);
                eat(parser, parser->current_token->type); // Consume the type identifier

                if (basicType == TYPE_FILE && parser->current_token &&
                    parser->current_token->type == TOKEN_OF) {
                    eat(parser, TOKEN_OF);
                    AST *elementType = typeSpecifier(parser, 1);
                    if (!elementType || elementType->type == AST_NOOP) {
                        errorParser(parser, "Invalid element type for file");
                        free(typeNameCopy);
                        freeAST(node);
                        return NULL;
                    }
                    setRight(node, elementType);
                }
            } else {
                // User-defined type reference
                AST *userType = lookupType(typeNameCopy);
                if (!userType && (strcasecmp(typeNameCopy, "class") == 0 || strcasecmp(typeNameCopy, "object") == 0)) {
                    char err_msg[160];
                    snprintf(err_msg, sizeof(err_msg),
                             "'%s' types are not supported: PSCAL Pascal has no classes or objects (a record can have methods)",
                             pscalPlainName(typeNameCopy));
                    free(typeNameCopy);
                    errorParserHere(parser, err_msg);
                    return NULL;
                }
                if (!userType && (strcasecmp(typeNameCopy, "specialize") == 0 || strcasecmp(typeNameCopy, "generic") == 0)) {
                    free(typeNameCopy);
                    errorParserHere(parser, "PSCAL Pascal has no generics");
                    return NULL;
                }
                if (!userType) {
                    char err_msg[200];
                    if (strcasecmp(typeNameCopy, "exception") == 0)
                        snprintf(err_msg, sizeof(err_msg), "Exception is not a type in PSCAL (it has no classes): "
                                 "in a handler copy E.Message or E.ClassName into a string and pass that");
                    else
                        snprintf(err_msg, sizeof(err_msg), "Undefined type '%s'", pscalPlainName(typeNameCopy));
                    errorParser(parser, err_msg);
                    free(typeNameCopy);
                    return NULL;
                }
                node = newASTNode(AST_TYPE_REFERENCE, initialToken); // Use initialToken
                setTypeAST(node, userType->var_type);
                node->right = userType; // Link to definition
                eat(parser, parser->current_token->type); // Consume the type identifier
            }
        }
        free(typeNameCopy);
        // Flow continues to the end, return node

    } else {
        // Error: Unexpected token starting a type specifier
        errorParser(parser, "Expected type identifier, '^', ARRAY, RECORD, or SET");
        return NULL;
    }

    // If node is still NULL after all checks, something went wrong internally
    if (!node) {
        errorParser(parser, "Internal error: typeSpecifier failed to create node");
        return NULL;
    }

    return node; // Return the created type specifier node
}

// Receives the TYPE NAME token (e.g., "tmyenum") as input
AST *parseEnumDefinition(Parser *parser, Token* enumTypeNameToken) {
    // Consume '(', create AST_ENUM_TYPE node using enumTypeNameToken (which is a valid copy)
    eat(parser, TOKEN_LPAREN);
    AST *node = newASTNode(AST_ENUM_TYPE, enumTypeNameToken);
    setTypeAST(node, TYPE_ENUM);

    int ordinal = 0;

    // Parse enumeration values (e.g., cred, cgreen, ...)
    while (currentTokenIsIdentifierLike(parser)) {

        // --- COPY the enum value token BEFORE calling eat ---
        Token *originalValueToken = parser->current_token;
        Token *copiedValueToken = copyToken(originalValueToken); // <<< COPY
        if (!copiedValueToken) {
             fprintf(stderr, "Memory allocation failed in parseEnumDefinition (copyToken)\n");
             pascalParseStop();
        }
        // ---
        declareName(parser, copiedValueToken, NAMES_TYPE);

        // Eat the ORIGINAL enum value token (e.g., "cred"); eatInternal frees it
        eat(parser, TOKEN_IDENTIFIER);

        // --- Create the AST node for this enum VALUE using the COPIED token ---
        // newASTNode will make its own copy of copiedValueToken
        AST *valueNode = newASTNode(AST_ENUM_VALUE, copiedValueToken); // <<< Use copied token
        // ---
        valueNode->i_val = ordinal++;
        setTypeAST(valueNode, TYPE_ENUM);
        
        addChild(node, valueNode); // Add value node as child of AST_ENUM_TYPE node

        // --- Symbol Table Handling (using copied token's value) ---
        insertGlobalSymbol(copiedValueToken->value, TYPE_ENUM, node);
        Symbol *symCheck = lookupGlobalSymbol(copiedValueToken->value);
        EnumObj *symCheck_enum_obj = symCheck && symCheck->value ? PSCAL_VALUE_PTR(*symCheck->value, EnumObj) : NULL;
        if (symCheck_enum_obj) {
            symCheck_enum_obj->ordinal = valueNode->i_val;
            /* Enum members are constants so mark them accordingly */
            symCheck->is_const = true;
        }
        // --- End Symbol Table Handling ---

        // --- Free the COPIED enum value token ---
        freeToken(copiedValueToken); // <<< Free the copy made for this loop iteration
        // ---

        // Check for comma or end of list
        if (parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA); // eatInternal frees the comma token
        } else {
            break; // Exit loop if no comma
        }
    }

    eat(parser, TOKEN_RPAREN); // eatInternal frees the ')' token
    /* {$packenum N} in force here fixes this type's least size. */
    node->i_val = pscalLexerPackEnum();

    return node; // Return the main AST_ENUM_TYPE node
}

AST *typeDeclaration(Parser *parser) {
    // --- COPY the token BEFORE calling eat ---
    Token *originalTypeNameToken = parser->current_token;
    // Basic check that we actually have an identifier
    if (!tokenIsIdentifierLike(originalTypeNameToken)) {
         errorParser(parser, "Expected type name identifier");
         // You might want better error handling/recovery here
         return newASTNode(AST_NOOP, NULL);
    }
    // Create a copy of the token that this function will own
    Token *copiedTypeNameToken = copyToken(originalTypeNameToken);
    if (!copiedTypeNameToken) {
        // Handle memory allocation error from copyToken if necessary
        fprintf(stderr, "Memory allocation failed in typeDeclaration (copyToken)\n");
        pascalParseStop();
    }
    // ---

    declareName(parser, copiedTypeNameToken, NAMES_TYPE);
    // Now eat the ORIGINAL token; eatInternal will free it
    eat(parser, TOKEN_IDENTIFIER);
    if (parser->current_token && parser->current_token->type == TOKEN_LESS) {
        char msg[MAX_SYMBOL_LENGTH + 96];
        snprintf(msg, sizeof(msg), "generic type '%s<...>': PSCAL Pascal has no generics",
                 copiedTypeNameToken->value ? copiedTypeNameToken->value : "?");
        errorParserHere(parser, msg);
    }
    eat(parser, TOKEN_EQUAL);

    AST *typeDefNode = NULL;

    // --- Create the main TYPE_DECL node using the COPIED token ---
    // newASTNode will make its own copy of copiedTypeNameToken
    AST *node = newASTNode(AST_TYPE_DECL, copiedTypeNameToken);
    // ---

    // Check for enum definition or other type specifier
    if (parser->current_token->type == TOKEN_LPAREN) {
        // Pass the COPIED token to parseEnumDefinition
        // parseEnumDefinition uses it (newASTNode inside makes another copy), but doesn't free it
        typeDefNode = parseEnumDefinition(parser, copiedTypeNameToken);
    } else {
        if (parser->current_token && parser->current_token->type == TOKEN_INTERFACE) {
            reserveTypePlaceholder(copiedTypeNameToken->value, TYPE_INTERFACE);
        }
        /* A record's methods may take or return the record itself
         * (`function Add(n: Integer): TStock;` inside TStock): the name is
         * known while the record is parsed. A field of the record's own type
         * is still refused (by the size check of the finished record). */
        if (parser->current_token && !lookupType(copiedTypeNameToken->value) &&
            (parser->current_token->type == TOKEN_RECORD || tokenMatchesKeyword(parser->current_token, "packed"))) {
            reserveTypePlaceholder(copiedTypeNameToken->value, TYPE_RECORD);
        }
        // parse typeSpecifier as before
        typeDefNode = typeSpecifier(parser, 1);
    }

    /* A record cannot hold itself (only a pointer to itself). */
    if (typeDefNode && typeDefNode->type == AST_RECORD_TYPE) {
        for (int fi = 0; fi < typeDefNode->child_count; fi++) {
            AST *field = typeDefNode->children[fi];
            AST *ft = (field && field->type == AST_VAR_DECL) ? field->right : NULL;
            if (ft && ft->type == AST_TYPE_REFERENCE && ft->token && ft->token->value &&
                strcasecmp(ft->token->value, copiedTypeNameToken->value) == 0) {
                char msg[MAX_SYMBOL_LENGTH * 2 + 96];
                const char *rn = copiedTypeNameToken->display ? copiedTypeNameToken->display : copiedTypeNameToken->value;
                snprintf(msg, sizeof(msg), "record '%s' cannot contain a field of its own type; use a pointer (^%s)",
                         pscalPlainName(rn), pscalPlainName(rn));
                errorParser(parser, msg);
                break;
            }
        }
    }
    setLeft(node, typeDefNode); // Link the actual type definition (enum, record, etc.)
    // Register the type using the value from the copied token
    insertType(copiedTypeNameToken->value, typeDefNode);
    noteEnumType(parser, copiedTypeNameToken->value, typeDefNode);
    if (typeDefNode && typeDefNode->type == AST_RECORD_TYPE) {
        registerRecordMethods(parser, copiedTypeNameToken->value, typeDefNode);
    }

    eat(parser, TOKEN_SEMICOLON);

    // --- Free the copy of the token we made at the beginning ---
    freeToken(copiedTypeNameToken); // Clean up the copy owned by this function
    // ---

    return node; // Return the main AST_TYPE_DECL node
}

// variable: Simple variable parsing (e.g., for param list names) - No changes needed here usually
AST *variable(Parser *parser) {
    Token *token = parser->current_token;
    if (!tokenIsIdentifierLike(token)){errorParser(parser,"Expected var name"); return NULL;}
    AST* node = newASTNode(AST_VARIABLE, token); // Uses copy
    eat(parser, token->type);
    // Does NOT parse field/array access
    return node;
}

AST *varDeclaration(Parser *parser, bool isGlobal /* Not used here, but kept */) {
    AST *groupNode = newASTNode(AST_VAR_DECL, NULL); // Temp node for names

    // 1. Parse variable list into groupNode children
    while (currentTokenIsIdentifierLike(parser)) {
        // Pass current_token directly to newASTNode, which handles copying.
        AST *varNode = newASTNode(AST_VARIABLE, parser->current_token);
        if (!varNode) { /* Malloc error */ freeAST(groupNode); pascalParseStop(); }

        // Eat the token *after* it has been copied by newASTNode.
        eat(parser, parser->current_token->type);

        addChild(groupNode, varNode);

        if (parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else { break; }
    }

    eat(parser, TOKEN_COLON);
    // 2. Parse the type specifier ONCE for the group
    AST *originalTypeNode = typeSpecifier(parser, 0);
    if (!originalTypeNode) { /* error handling */ freeAST(groupNode); return NULL; }
    declareNames(parser, groupNode);

    /* `v: T absolute other`: v shares other's storage (semantic.c,
     * pasLowerAbsolute). A real-mode memory address ($40:$6C) has no
     * meaning here. */
    AST *absoluteTarget = NULL;
    if (parser->current_token && tokenIsIdentifierLike(parser->current_token) &&
        tokenMatchesKeyword(parser->current_token, "absolute")) {
        eat(parser, parser->current_token->type);
        if (currentTokenIsIdentifierLike(parser)) {
            absoluteTarget = newASTNode(AST_VARIABLE, parser->current_token);
            eat(parser, parser->current_token->type);
            if (parser->current_token &&
                (parser->current_token->type == TOKEN_PERIOD || parser->current_token->type == TOKEN_LBRACKET ||
                 parser->current_token->type == TOKEN_CARET)) {
                errorParser(parser, "'absolute' names a whole variable, not a field, element or dereference");
                freeAST(absoluteTarget);
                freeAST(groupNode);
                freeAST(originalTypeNode);
                return NULL;
            }
        } else {
            errorParser(parser, "'absolute' at a memory address is not supported: PSCAL programs have no "
                                "real-mode memory; 'absolute' may name a variable of the same type, an "
                                "ordinal of the same size or an untyped parameter");
            freeAST(groupNode);
            freeAST(originalTypeNode);
            return NULL;
        }
    }

    // Optional initializer after type
    AST *initNode = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_EQUAL) {
        eat(parser, TOKEN_EQUAL);
        if (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
            !initializerIsRecordConstant(parser) && !typeIsScalarForInitializer(originalTypeNode)) {
            initNode = parseArrayInitializer(parser);
        } else {
            initNode = expression(parser);
        }
    }

    AST *finalCompoundNode = newASTNode(AST_COMPOUND, NULL);

    // 3. Create final VAR_DECL nodes, creating COPIES of type nodes for each
    for (int i = 0; i < groupNode->child_count; ++i) {
        AST *var_decl_node = newASTNode(AST_VAR_DECL, NULL);
        if (!var_decl_node) { /* Malloc check */ freeAST(groupNode); freeAST(initNode); freeAST(finalCompoundNode); pascalParseStop(); }
        // var_type will be set after copying the type node.

        // Transfer the name node (AST_VARIABLE) from groupNode
        var_decl_node->child_count = 1;
        var_decl_node->child_capacity = 1;
        var_decl_node->children = malloc(sizeof(AST*));
        if (!var_decl_node->children) { /* error handling */ freeAST(groupNode); freeAST(originalTypeNode); freeAST(var_decl_node); freeAST(finalCompoundNode); pascalParseStop(); }

        var_decl_node->children[0] = groupNode->children[i]; // Transfer pointer
        groupNode->children[i] = NULL; // Nullify in groupNode
        if (var_decl_node->children[0]) {
             var_decl_node->children[0]->parent = var_decl_node; // Set parent
        }

        // --- Create a DEEP COPY of the typeNode using copyAST ---
        AST* typeNodeCopy = copyAST(originalTypeNode);
        if (!typeNodeCopy) { /* error handling */ freeAST(groupNode); freeAST(originalTypeNode); freeAST(var_decl_node); freeAST(finalCompoundNode); pascalParseStop(); }
        setRight(var_decl_node, typeNodeCopy); // Link VAR_DECL to the UNIQUE copy

        if (absoluteTarget) {
            setExtra(var_decl_node, copyAST(absoluteTarget));
            var_decl_node->is_absolute = true;
        }

        // Copy initializer, if any
        if (initNode) {
            AST *initCopy = copyAST(initNode);
            if (!initCopy) { freeAST(groupNode); freeAST(originalTypeNode); freeAST(initNode); freeAST(var_decl_node); freeAST(finalCompoundNode); pascalParseStop(); }
            setLeft(var_decl_node, initCopy);
        }

        // Ensure the declared variable's type matches the copied type node.
        // This avoids cases where a previous declaration (e.g., an array)
        // leaks its var_type into a subsequent enum declaration.
        var_decl_node->var_type = typeNodeCopy->var_type;

        // If the resolved type ultimately refers to an enum definition,
        // force the VAR_DECL node to carry TYPE_ENUM rather than whatever
        // var_type happened to be set on the copied node (e.g. TYPE_ARRAY).
        AST *enumCheck = typeNodeCopy;
        if (enumCheck && enumCheck->type == AST_TYPE_REFERENCE && enumCheck->right) {
            enumCheck = enumCheck->right;
        }
        if (enumCheck && enumCheck->type == AST_ENUM_TYPE) {
            var_decl_node->var_type = TYPE_ENUM;
        }
        // ---

        addChild(finalCompoundNode, var_decl_node);
    }

    // --- Free the ORIGINAL typeNode returned by typeSpecifier ---
    freeAST(originalTypeNode);
    if (initNode) freeAST(initNode);
    if (absoluteTarget) freeAST(absoluteTarget);

    // Free the temporary groupNode (its children pointers were nulled out)
    freeAST(groupNode);

    // Return single node or compound node
    if (finalCompoundNode->child_count == 1) {
         AST* single_var_decl = finalCompoundNode->children[0];
         single_var_decl->parent = NULL;
         free(finalCompoundNode->children);
         finalCompoundNode->children = NULL;
         finalCompoundNode->child_count = 0;
         free(finalCompoundNode);
         return single_var_decl;
    }

    return finalCompoundNode; // Return compound node containing multiple VAR_DECLs
}

AST *functionDeclaration(Parser *parser, bool in_interface) {
    eat(parser, TOKEN_FUNCTION);
    Token *copiedFuncNameToken = parseQualifiedRoutineName(parser, "Expected function name after FUNCTION");
    if (!copiedFuncNameToken) {
        return newASTNode(AST_NOOP, NULL);
    }

    AST *node = newASTNode(AST_FUNCTION_DECL, copiedFuncNameToken);
    node->is_forward_decl = in_interface;
    enterRoutine(parser);
    // newASTNode makes its own copy, so we can free copiedFuncNameToken after node creation
    // BUT we assign node->token to copiedFuncNameToken in newASTNode, so freeToken(copiedFuncNameToken)
    // at the end of this function is correct if newASTNode's copy is what's stored in node->token.
    // Let's assume newASTNode copies and manages its own token, so free our copy here.
    // freeToken(copiedFuncNameToken); // No, newASTNode uses it. Free at end.

    AST *params = NULL;
    // Check for and parse parameters
    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
#ifdef DEBUG
        fprintf(stderr, "[DEBUG FUNC_DECL_PARAMS] Detected LPAREN, entering parameter parsing for function '%s'.\n", copiedFuncNameToken->value);
        fflush(stderr);
#endif
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
            params = paramList(parser); // paramList handles parsing multiple params and their types
        }
        if (parser->current_token && parser->current_token->type == TOKEN_RPAREN) {
             eat(parser, TOKEN_RPAREN);
        } else {
             char err_msg[128];
             snprintf(err_msg, sizeof(err_msg), "Expected ')' to close parameter list for function '%s', got %s",
                      pscalPlainName(copiedFuncNameToken->value),
                      parser->current_token ? tokenTypeToString(parser->current_token->type) : "EOF");
             errorParserHere(parser, err_msg);
             if(params) freeAST(params);
             if(node) freeAST(node); // freeAST will handle node->token
             else if(copiedFuncNameToken) freeToken(copiedFuncNameToken); // If node wasn't created
             return NULL;
        }
    }

    // Attach parsed parameters as children to the function declaration node
    if (params) {
        if (params->type == AST_COMPOUND && params->child_count > 0) { // paramList returns AST_COMPOUND
            node->children = params->children;
            node->child_count = params->child_count;
            node->child_capacity = params->child_capacity;
            astTakeDepth(node, params);
            for(int i=0; i < node->child_count; i++) {
                if(node->children[i]) node->children[i]->parent = node;
            }
            params->children = NULL; // Nullify to prevent double free by freeAST(params)
            params->child_count = 0;
            params->child_capacity = 0;
        }
        freeAST(params); // Free the AST_COMPOUND wrapper node from paramList
    }
    
    // After parameters (if any) are handled, expect a colon for the return type
#ifdef DEBUG
    fprintf(stderr, "[DEBUG FUNC_DECL_RET] Expecting COLON for return type of function '%s'. Current token: %s ('%s')\n",
            copiedFuncNameToken->value,
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
            (parser->current_token && parser->current_token->value) ? parser->current_token->value : "NULL_VALUE");
    fflush(stderr);
#endif
    bool header_ends = parser->current_token && parser->current_token->type == TOKEN_SEMICOLON;
    if (!header_ends || in_interface || node->child_count > 0 || !takeEarlierHeader(parser, node)) {
        eat(parser, TOKEN_COLON); // Expects ':' for return type

        AST *returnType = typeSpecifier(parser, 0); // Parse the return type
        if (!returnType || returnType->type == AST_NOOP) {
            errorParser(parser, "Invalid return type for function");
            if(node) freeAST(node); else if(copiedFuncNameToken) freeToken(copiedFuncNameToken);
            return newASTNode(AST_NOOP, NULL);
        }
        setRight(node, returnType);         // Return type stored in 'right'
        node->var_type = returnType->var_type; // Set the function's var_type to its return type
    }

    // Handle implementation part (body) if not in an interface section
    HashTable *outer_table = current_procedure_table;
    HashTable *my_table = NULL;

#ifdef DEBUG
    fprintf(stderr, "[DEBUG FUNC_DECL_BODY] Expecting SEMICOLON after header for function '%s'. Current token: %s ('%s')\n",
            copiedFuncNameToken->value,
            parser->current_token ? tokenTypeToString(parser->current_token->type) : "NULL_TOKEN",
            (parser->current_token && parser->current_token->value) ? parser->current_token->value : "NULL_VALUE");
    fflush(stderr);
#endif
    eat(parser, TOKEN_SEMICOLON);

    if (parser->current_token && parser->current_token->type == TOKEN_INLINE) {
        node->is_inline = true;
        eat(parser, TOKEN_INLINE);
        eat(parser, TOKEN_SEMICOLON);
    }

    if (parser->current_token && parser->current_token->type == TOKEN_FORWARD) {
        node->is_forward_decl = true;
        eat(parser, TOKEN_FORWARD);
        if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
            errorParser(parser, "Expected ';' after FORWARD directive");
        }
        eat(parser, TOKEN_SEMICOLON);
    }

    if (!node->is_forward_decl) {
        my_table = pushProcedureTable();
        AST *saved_routine = parser->current_routine;
        parser->current_routine = node;
        int outer_constants = compilerConstantsEnterRoutine();
        AST *local_declarations = declarations(parser, false);

        AST *blockNode = newASTNode(AST_BLOCK, NULL);
        addChild(blockNode, local_declarations);
        blockNode->is_global_scope = false;
        setExtra(node, blockNode);
        AST *compound_body = compoundStatement(parser);
        addChild(blockNode, compound_body);
        compilerConstantsLeaveRoutine(outer_constants);
        parser->current_routine = saved_routine;
        node->symbol_table = (Symbol*)my_table;
        popProcedureTable(false);
    }
    leaveRoutine(parser);

    addProcedure(parser, node, parser->current_unit_name_context, outer_table); // Registers the function
    
    // copiedFuncNameToken was used by newASTNode which made its own copy if needed,
    // or took ownership if newASTNode doesn't copy.
    // Assuming newASTNode *does* copy via copyToken:
    if (copiedFuncNameToken && (!node || node->token != copiedFuncNameToken)) {
       // This freeToken might be redundant if newASTNode's token is the one pointed to by node->token
       // and freeAST(node) will handle it.
       // For safety, if newASTNode makes a copy, this copiedFuncNameToken is ours to free.
       // Let's rely on freeAST(node) to free node->token.
       // The original copiedFuncNameToken here is distinct from node->token if newASTNode copies.
    }
    // If newASTNode sets node->token = copyToken(passed_token), then freeToken(copiedFuncNameToken)
    // is correct here because copiedFuncNameToken is the one we made with copyToken earlier.
    // The token *inside* the AST (node->token) will be freed when 'node' is freed.
    freeToken(copiedFuncNameToken);


    return node;
}

AST *paramList(Parser *parser) {
    AST *compound = newASTNode(AST_COMPOUND, NULL);
    bool sawDefault = false;
    while (parser->current_token->type != TOKEN_RPAREN) {
        int byRef = 0;
        bool isConst = false;
        bool hadModifier = false;
        if (parser->current_token) {
            bool isVarModifier = parser->current_token->type == TOKEN_VAR;
            bool isConstModifier = parser->current_token->type == TOKEN_CONST;
            isConst = isConstModifier;
            bool isOutModifier = parser->current_token->type == TOKEN_IDENTIFIER &&
                                 tokenMatchesKeyword(parser->current_token, "out");
            if (isVarModifier || isConstModifier || isOutModifier) {
                if (isVarModifier || isOutModifier) {
                    byRef = 1;
                }
                hadModifier = true;
                eat(parser, parser->current_token->type);
            }
        }

        AST *group = newASTNode(AST_VAR_DECL, NULL); // Temp node for names
        while (1) { // Parse identifier names into group->children
            if (!currentTokenIsIdentifierLike(parser)) { errorParser(parser, "Expected identifier in parameter list"); freeAST(group); freeAST(compound); return NULL; }
            
            // Directly use current_token to create the node, which copies it internally.
            AST *id_node = newASTNode(AST_VARIABLE, parser->current_token);
            if (!id_node) { fprintf(stderr, "Memory allocation failed for id_node in paramList\n"); freeAST(group); freeAST(compound); pascalParseStop(); }
            
            // Eat the token AFTER it has been safely copied.
            eat(parser, parser->current_token->type);
            
            addChild(group, id_node);

            if (parser->current_token->type == TOKEN_COMMA) { eat(parser, TOKEN_COMMA); }
            else { break; }
        }

        /* An untyped parameter, `var x`, `const x` or `out x` with no type:
         * a reference to the caller's variable of any type, as in Free
         * Pascal. It is declared a Pointer passed by value; the semantic
         * pass makes each call pass @arg and lets the body use x only
         * through a cast T(x), @x, or as Move's, FillChar's, BlockRead's,
         * BlockWrite's or another untyped parameter's argument
         * (pasLowerUntypedParams). */
        bool untypedParam = false;
        AST *originalTypeNode = NULL;
        if (hadModifier && parser->current_token &&
            (parser->current_token->type == TOKEN_SEMICOLON || parser->current_token->type == TOKEN_RPAREN)) {
            untypedParam = true;
            Token *ptrTok = newToken(TOKEN_POINTER, "pointer", parser->current_token->line, 0);
            originalTypeNode = newASTNode(AST_POINTER_TYPE, ptrTok);
            freeToken(ptrTok);
            setTypeAST(originalTypeNode, TYPE_POINTER);
        } else {
            eat(parser, TOKEN_COLON);
            originalTypeNode = typeSpecifier(parser, 1); // Parse type ONCE
        }
        if (!originalTypeNode) { errorParser(parser, "Failed to parse type specifier in parameter list"); freeAST(group); freeAST(compound); return NULL; }

        declareNames(parser, group);
        setTypeAST(group, originalTypeNode->var_type); // Optional: set type on temp group

        /* A default value, `x: Integer = 5`. It is a constant, it belongs to
         * one value parameter, and every parameter after it has one too; a
         * call that leaves the argument off gets a copy of the expression
         * (pascalApplyDefaultArguments). */
        AST *defaultNode = NULL;
        if (parser->current_token && parser->current_token->type == TOKEN_EQUAL) {
            const char *problem = NULL;
            if (byRef) {
                problem = "A var or out parameter cannot have a default value";
            } else if (group->child_count != 1) {
                problem = "A default value belongs to one parameter; declare each parameter that has one on its own";
            }
            eat(parser, TOKEN_EQUAL);
            defaultNode = expression(parser);
            if (!defaultNode || defaultNode->type == AST_NOOP) {
                errorParser(parser, "Expected a constant after '=' in parameter list");
                freeAST(defaultNode); freeAST(originalTypeNode); freeAST(group); freeAST(compound);
                return NULL;
            }
            if (!problem && defaultNode->type != AST_NIL) {
                Value dv = evaluateCompileTimeValue(defaultNode);
                if (dv.type == TYPE_VOID || dv.type == TYPE_UNKNOWN) {
                    problem = "A parameter's default value must be a constant";
                }
                freeValue(&dv);
            }
            if (problem) {
                errorParser(parser, problem);
                freeAST(defaultNode); freeAST(originalTypeNode); freeAST(group); freeAST(compound);
                return NULL;
            }
            sawDefault = true;
        } else if (sawDefault) {
            char msg[160];
            const char *pname = (group->child_count > 0 && group->children[0]->token &&
                                 group->children[0]->token->value) ? group->children[0]->token->value : "?";
            snprintf(msg, sizeof(msg),
                     "Parameter '%s' needs a default value, because a parameter before it has one", pscalPlainName(pname));
            errorParser(parser, msg);
            freeAST(originalTypeNode); freeAST(group); freeAST(compound);
            return NULL;
        }

        for (int i = 0; i < group->child_count; i++) {
            AST *param_decl = newASTNode(AST_VAR_DECL, NULL);
            if (!param_decl) { /* Malloc Check */ freeAST(originalTypeNode); freeAST(group); freeAST(compound); pascalParseStop(); }
            param_decl->child_count = 1;
            param_decl->child_capacity = 1;
            param_decl->children = malloc(sizeof(AST *));
            if (!param_decl->children) { /* Malloc Check */ freeAST(originalTypeNode); freeAST(group); freeAST(compound); freeAST(param_decl); pascalParseStop(); }

            // Instead of copying the token, just copy the AST node which is safer.
            param_decl->children[0] = copyAST(group->children[i]);
            if (!param_decl->children[0]) { /* Malloc check */ freeAST(originalTypeNode); freeAST(group); freeAST(compound); freeAST(param_decl); pascalParseStop(); }

            param_decl->children[0]->parent = param_decl;

            // Make a unique copy of the parsed type node for this parameter
            AST* typeNodeCopy = copyAST(originalTypeNode);
            if (!typeNodeCopy) {
                fprintf(stderr, "Memory allocation failed copying type node in paramList\n");
                freeAST(group);
                freeAST(compound);
                freeAST(param_decl);
                freeAST(originalTypeNode);
                pascalParseStop();
            }

            setRight(param_decl, typeNodeCopy);      // Store the full type on the right pointer
            param_decl->type_def = typeNodeCopy;      // Mirror on type_def for later lookups

            // Ensure the VAR_DECL reflects the array nature of the parameter
            param_decl->var_type = typeNodeCopy->var_type;
            param_decl->by_ref = untypedParam ? 0 : byRef;
            param_decl->is_const_param = isConst;
            param_decl->untyped_param = untypedParam;
            param_decl->children[0]->untyped_param = untypedParam;
            if (typeNodeCopy->var_type == TYPE_ARRAY) {
                param_decl->var_type = TYPE_ARRAY;
            }
            if (defaultNode) {
                setLeft(param_decl, copyAST(defaultNode));
            }

            addChild(compound, param_decl);
        }

        // --- Free the ORIGINAL typeNode returned by typeSpecifier ---
        freeAST(originalTypeNode); // <<< Free the node returned by typeSpecifier
        if (defaultNode) freeAST(defaultNode);

        freeAST(group); // Free temp name group

        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
        } else if (parser->current_token->type != TOKEN_RPAREN) { errorParser(parser, "Expected ';' or ')' after parameter declaration"); freeAST(compound); return NULL; }
        else { break; }
    }
    return compound;
}

AST* compoundStatement(Parser *parser) {
    eat(parser, TOKEN_BEGIN);
    AST *node = newASTNode(AST_COMPOUND, NULL); // Assuming AST_COMPOUND is correct type

    while (1) { // Loop until explicitly broken or END is consumed
        // Skip any optional leading/multiple semicolons
        while (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
        }

        // Check for the end of the block *before* trying to parse a statement
        if (parser->current_token->type == TOKEN_END) {
            break; // Found the end of this compound statement
        }
        if (parser->current_token->type == TOKEN_PERIOD) {
             /* `begin ... .` without END: an error, as in Free Pascal. It
              * used to end the block and, mid-program, the program, dropping
              * the rest without a word. */
             errorParser(parser, "Expected END, found '.'");
             break;
        }

        // Parse one statement within the block
        AST *stmt = statement(parser);
        if (!stmt) {
             break; // Stop processing compound block if a statement failed
        } else {
             addChild(node, stmt);
        }

        // Now, determine if we expect a semicolon separator or the end of the block
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
             if (parser->current_token->type == TOKEN_END) {
                 break;
             }
             if (parser->current_token->type == TOKEN_PERIOD) {
                 errorParser(parser, "Expected END, found '.'");
                 break;
             }

        } else if (parser->current_token->type == TOKEN_END) {
            break;
        } else if (parser->current_token->type == TOKEN_PERIOD) {
             errorParser(parser, "Expected ';' or END, found '.'");
             break;
        }
         else {
            // --- CORRECTED DEBUG PRINT HERE ---
            #ifdef DEBUG
            fprintf(stderr, "\n[DEBUG_ERROR] In compoundStatement loop after parsing a statement.\n");
            fprintf(stderr, "[DEBUG_ERROR] Expected SEMICOLON or END, but found Token Type: %d (%s), Value: '%s' at Line %d, Col %d\n\n",
                    parser->current_token->type,
                    tokenTypeToString(parser->current_token->type),
                    parser->current_token->value ? parser->current_token->value : "NULL",
                    parser->current_token->line,
                    parser->current_token->column
                   );
            fflush(stderr);
            #endif
            // --- END CORRECTED DEBUG PRINT ---

            if (parser->current_token->type == TOKEN_ELSE) {
                errorOrphanElse(parser);
            } else {
                errorParser(parser, "Expected semicolon or END after statement in compound block");
            }

            break; // Exit loop on error
        }
    } // End while(1)

    // After the loop, consume the END token (unless it was program end '.')
    {
       if (parser->current_token->type == TOKEN_END) {
          eat(parser, TOKEN_END);
       } else if (parser->current_token->type != TOKEN_PERIOD) {
           errorParser(parser, "Expected END");
       }
    }
    return node;
}

static AST *parseStatementListUntil(Parser *parser, TokenType terminator, const char *contextName) {
    AST *node = newASTNode(AST_COMPOUND, NULL);
    if (!node) {
        return NULL;
    }

    while (1) {
        if (!parser->current_token) {
            char error_msg[160];
            snprintf(error_msg, sizeof(error_msg), "Unexpected EOF while parsing %s block", contextName ? contextName : "statement");
            errorParser(parser, error_msg);
            break;
        }

        while (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
        }

        if (!parser->current_token || parser->current_token->type == terminator) {
            break;
        }
        if (parser->current_token->type == TOKEN_EOF || parser->current_token->type == TOKEN_PERIOD) {
            char error_msg[160];
            snprintf(error_msg, sizeof(error_msg), "Expected %s to terminate %s block",
                     tokenTypeToString(terminator),
                     contextName ? contextName : "statement");
            errorParser(parser, error_msg);
            break;
        }

        AST *stmt = statement(parser);
        if (!stmt) {
            break;
        }
        addChild(node, stmt);

        if (!parser->current_token || parser->current_token->type == terminator) {
            break;
        }
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }

        if (parser->current_token->type == TOKEN_ELSE) {
            errorOrphanElse(parser);
            break;
        }
        char error_msg[192];
        snprintf(error_msg, sizeof(error_msg),
                 "Expected semicolon or %s after statement in %s block",
                 tokenTypeToString(terminator),
                 contextName ? contextName : "statement");
        errorParser(parser, error_msg);
        break;
    }

    return node;
}

static AST *parseStatementListUntilEither(Parser *parser, TokenType terminatorA, TokenType terminatorB, const char *contextName) {
    AST *node = newASTNode(AST_COMPOUND, NULL);
    if (!node) {
        return NULL;
    }

    while (1) {
        if (!parser->current_token) {
            char error_msg[160];
            snprintf(error_msg, sizeof(error_msg), "Unexpected EOF while parsing %s block", contextName ? contextName : "statement");
            errorParser(parser, error_msg);
            break;
        }

        while (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
        }

        if (!parser->current_token ||
            parser->current_token->type == terminatorA ||
            parser->current_token->type == terminatorB) {
            break;
        }
        if (parser->current_token->type == TOKEN_EOF || parser->current_token->type == TOKEN_PERIOD) {
            char error_msg[192];
            snprintf(error_msg, sizeof(error_msg), "Expected %s or %s to terminate %s block",
                     tokenTypeToString(terminatorA),
                     tokenTypeToString(terminatorB),
                     contextName ? contextName : "statement");
            errorParser(parser, error_msg);
            break;
        }

        AST *stmt = statement(parser);
        if (!stmt) {
            break;
        }
        addChild(node, stmt);

        if (!parser->current_token ||
            parser->current_token->type == terminatorA ||
            parser->current_token->type == terminatorB) {
            break;
        }
        if (parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }

        if (parser->current_token->type == TOKEN_ELSE) {
            errorOrphanElse(parser);
            break;
        }
        char error_msg[224];
        snprintf(error_msg, sizeof(error_msg),
                 "Expected semicolon or %s/%s after statement in %s block",
                 tokenTypeToString(terminatorA),
                 tokenTypeToString(terminatorB),
                 contextName ? contextName : "statement");
        errorParser(parser, error_msg);
        break;
    }

    return node;
}

static bool pasTreeHasLabel(AST *n, const char *name) {
    if (!n || astNoRoomFor(n)) return false;
    if (n->type == AST_LABEL && n->token && n->token->value && strcasecmp(n->token->value, name) == 0) return true;
    if (pasTreeHasLabel(n->left, name) || pasTreeHasLabel(n->right, name) || pasTreeHasLabel(n->extra, name)) return true;
    for (int i = 0; i < n->child_count; i++) {
        if (pasTreeHasLabel(n->children[i], name)) return true;
    }
    return false;
}

/* A goto inside a try statement whose label is outside it: refused, as in
 * Free Pascal, since the jump would skip the finally part or leave the
 * handler's exception pending. */
static const char *pasGotoLeavingTree(AST *n, AST *root) {
    if (!n || astNoRoomFor(n)) return NULL;
    if (n->type == AST_GOTO && n->token && n->token->value && !pasTreeHasLabel(root, n->token->value)) {
        return n->token->value;
    }
    const char *hit = pasGotoLeavingTree(n->left, root);
    if (!hit) hit = pasGotoLeavingTree(n->right, root);
    if (!hit) hit = pasGotoLeavingTree(n->extra, root);
    for (int i = 0; !hit && i < n->child_count; i++) hit = pasGotoLeavingTree(n->children[i], root);
    return hit;
}

static AST *tryStatementInner(Parser *parser);

static AST *tryStatement(Parser *parser) {
    AST *node = tryStatementInner(parser);
    if (node && node->type == AST_TRY) {
        const char *label = pasGotoLeavingTree(node, node);
        if (label) {
            char msg[256];
            snprintf(msg, sizeof(msg),
                     "goto %s jumps out of a try statement; a jump into or out of a try is not allowed", label);
            errorParser(parser, msg);
        }
    }
    return node;
}

static AST *tryStatementInner(Parser *parser) {
    eat(parser, TOKEN_TRY);

    AST *tryBlock = parseStatementListUntilEither(parser, TOKEN_EXCEPT, TOKEN_FINALLY, "TRY");
    if (!parser->current_token ||
        (parser->current_token->type != TOKEN_EXCEPT && parser->current_token->type != TOKEN_FINALLY)) {
        errorParser(parser, "Expected EXCEPT or FINALLY in TRY statement");
        if (tryBlock) {
            freeAST(tryBlock);
        }
        return newASTNode(AST_NOOP, NULL);
    }

    if (parser->current_token->type == TOKEN_FINALLY) {
        eat(parser, TOKEN_FINALLY);

        AST *finallyBlock = parseStatementListUntil(parser, TOKEN_END, "FINALLY");
        if (!parser->current_token || parser->current_token->type != TOKEN_END) {
            errorParser(parser, "Expected END to close TRY/FINALLY statement");
            if (tryBlock) {
                freeAST(tryBlock);
            }
            if (finallyBlock) {
                freeAST(finallyBlock);
            }
            return newASTNode(AST_NOOP, NULL);
        }
        eat(parser, TOKEN_END);

        AST *finallyNode = newASTNode(AST_FINALLY, NULL);
        setRight(finallyNode, finallyBlock);

        AST *tryNode = newASTNode(AST_TRY, NULL);
        setLeft(tryNode, tryBlock);
        setRight(tryNode, finallyNode);
        return tryNode;
    }

    eat(parser, TOKEN_EXCEPT);

    /* One AST_CATCH per handler, chained through `extra`:
     *   on E: T do s;   token T, left E      on T do s;   token T
     *   else s...       i_val 1              a bare except part: no token */
    AST *catchNode = NULL;
    AST *catchTail = NULL;
    bool handlerError = false;

    if (parser->current_token && parser->current_token->type == TOKEN_ON) {
        while (!handlerError && parser->current_token && parser->current_token->type == TOKEN_ON) {
            eat(parser, TOKEN_ON);
            Token *firstTok = (parser->current_token && parser->current_token->type == TOKEN_IDENTIFIER)
                                  ? copyToken(parser->current_token) : NULL;
            Token *typeTok = NULL;
            Token *varTok = NULL;
            if (!firstTok) {
                errorParser(parser, "Expected exception variable or type name after ON");
                handlerError = true;
                break;
            }
            eat(parser, TOKEN_IDENTIFIER);
            if (parser->current_token && parser->current_token->type == TOKEN_COLON) {
                eat(parser, TOKEN_COLON);
                varTok = firstTok;
                if (!parser->current_token || parser->current_token->type != TOKEN_IDENTIFIER) {
                    errorParser(parser, "Expected exception type name after ':' in handler");
                    freeToken(varTok);
                    handlerError = true;
                    break;
                }
                typeTok = copyToken(parser->current_token);
                eat(parser, TOKEN_IDENTIFIER);
            } else {
                typeTok = firstTok;
            }
            if (!parser->current_token || parser->current_token->type != TOKEN_DO) {
                errorParser(parser, "Expected DO in exception handler");
                if (varTok) freeToken(varTok);
                freeToken(typeTok);
                handlerError = true;
                break;
            }
            eat(parser, TOKEN_DO);

            AST *clause = newASTNode(AST_CATCH, typeTok);
            freeToken(typeTok);
            if (varTok) {
                setLeft(clause, newASTNode(AST_VARIABLE, varTok));
                freeToken(varTok);
            }
            AST *body = NULL;
            if (parser->current_token && parser->current_token->type != TOKEN_SEMICOLON &&
                parser->current_token->type != TOKEN_END && parser->current_token->type != TOKEN_ELSE) {
                body = statement(parser);
            }
            if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
                eat(parser, TOKEN_SEMICOLON);
            }
            setRight(clause, body);
            if (catchTail) setExtra(catchTail, clause); else catchNode = clause;
            catchTail = clause;
        }
        if (!handlerError && parser->current_token && parser->current_token->type == TOKEN_ELSE) {
            eat(parser, TOKEN_ELSE);
            AST *clause = newASTNode(AST_CATCH, NULL);
            clause->i_val = 1;
            setRight(clause, parseStatementListUntil(parser, TOKEN_END, "EXCEPT"));
            if (catchTail) setExtra(catchTail, clause); else catchNode = clause;
            catchTail = clause;
        }
    } else {
        catchNode = newASTNode(AST_CATCH, NULL);
        setRight(catchNode, parseStatementListUntil(parser, TOKEN_END, "EXCEPT"));
    }

    if (handlerError) {
        freeAST(tryBlock);
        if (catchNode) freeAST(catchNode);
        return newASTNode(AST_NOOP, NULL);
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_END) {
        errorParser(parser, "Expected END to close TRY/EXCEPT statement");
        if (tryBlock) {
            freeAST(tryBlock);
        }
        if (catchNode) {
            freeAST(catchNode);
        }
        return newASTNode(AST_NOOP, NULL);
    }
    eat(parser, TOKEN_END);

    AST *tryNode = newASTNode(AST_TRY, NULL);
    setLeft(tryNode, tryBlock);
    setRight(tryNode, catchNode);
    return tryNode;
}

static AST *raiseStatement(Parser *parser) {
    Token *raiseToken = copyToken(parser->current_token);
    int line = raiseToken ? raiseToken->line : (parser->lexer ? parser->lexer->line : 0);
    eat(parser, TOKEN_RAISE);

    AST *raiseExpr = NULL;
    const char *className = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_IDENTIFIER &&
        parser->current_token->value) {
        /* raise EName.Create(msg) and raise EName.CreateFmt(fmt, [args]):
         * PSCAL has no classes, so the name is one of a fixed list and only
         * the name and the message travel with the exception. */
        Token *next = peekToken(parser);
        bool dotted = next && next->type == TOKEN_PERIOD;
        if (next) freeToken(next);
        if (dotted) {
            /* Any other dotted name (a record's field, say) is an ordinary
             * expression. */
            className = pascalExceptionCanonicalName(parser->current_token->value);
        }
        if (className) {
            eat(parser, TOKEN_IDENTIFIER);
            eat(parser, TOKEN_PERIOD);
            bool fmt = parser->current_token && parser->current_token->value &&
                       strcasecmp(parser->current_token->value, "CreateFmt") == 0;
            if (!fmt && !(parser->current_token && parser->current_token->value &&
                          strcasecmp(parser->current_token->value, "Create") == 0)) {
                errorParser(parser, "Expected Create or CreateFmt after the exception type");
            }
            eat(parser, TOKEN_IDENTIFIER);
            if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
                eat(parser, TOKEN_LPAREN);
                raiseExpr = expression(parser);
                if (fmt) {
                    Token *fmtTok = newToken(TOKEN_IDENTIFIER, "Format", line, 0);
                    AST *call = newASTNode(AST_PROCEDURE_CALL, fmtTok);
                    freeToken(fmtTok);
                    addChild(call, raiseExpr);
                    eat(parser, TOKEN_COMMA);
                    addChild(call, expression(parser));
                    raiseExpr = call;
                }
                eat(parser, TOKEN_RPAREN);
            } else {
                Token *emptyTok = newToken(TOKEN_STRING_CONST, "", line, 0);
                raiseExpr = newASTNode(AST_STRING, emptyTok);
                freeToken(emptyTok);
            }
        }
    }
    if (!className && parser->current_token && !tokenTerminatesStatement(parser->current_token->type)) {
        raiseExpr = expression(parser);
    }

    AST *node = newASTNode(AST_THROW, raiseToken);
    if (raiseToken) {
        freeToken(raiseToken);
    }
    node->i_val = line;
    setLeft(node, raiseExpr);
    if (className) {
        Token *classTok = newToken(TOKEN_STRING_CONST, className, line, 0);
        setRight(node, newASTNode(AST_STRING, classTok));
        freeToken(classTok);
    }
    return node;
}

static AST *withStatement(Parser *parser) {
    eat(parser, TOKEN_WITH);

    AST *with_list = newASTNode(AST_COMPOUND, NULL);
    if (!with_list) {
        return NULL;
    }

    do {
        AST *target = expression(parser);
        if (!target || target->type == AST_NOOP) {
            errorParser(parser, "Expected record expression after WITH");
            freeAST(with_list);
            return newASTNode(AST_NOOP, NULL);
        }

        AST *with_node = newASTNode(AST_WITH, NULL);
        setLeft(with_node, target);
        addChild(with_list, with_node);

        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else {
            break;
        }
    } while (1);

    if (!parser->current_token || parser->current_token->type != TOKEN_DO) {
        errorParser(parser, "Expected DO after WITH expression");
        freeAST(with_list);
        return newASTNode(AST_NOOP, NULL);
    }
    eat(parser, TOKEN_DO);

    AST *body = controlledStatement(parser);
    if (!body || body->type == AST_NOOP) {
        errorParser(parser, "Expected statement after WITH ... DO");
        freeAST(with_list);
        return newASTNode(AST_NOOP, NULL);
    }

    AST *result = body;
    for (int i = with_list->child_count - 1; i >= 0; i--) {
        AST *with_node = with_list->children[i];
        with_list->children[i] = NULL;
        setRight(with_node, result);
        result = with_node;
    }

    with_list->child_count = 0;
    freeAST(with_list);
    return result;
}

/* Include(S, X) and Exclude(S, X), the System routines, are S += [X]
 * and S -= [X], unless the program declares a routine of that name. */
static AST *pascalRewriteIncludeExclude(Parser *parser, AST *node) {
    /* Assert(...) is checked only after {$C+} or {$ASSERTIONS ON}, as in Free
     * Pascal; otherwise the call, its arguments included, is not compiled. */
    if (node && node->type == AST_PROCEDURE_CALL && !node->left && node->token &&
        node->token->value && strcasecmp(node->token->value, "assert") == 0 &&
        !lookupProcedure("assert") && parser && parser->lexer &&
        !parser->lexer->assertions_enabled) {
        freeAST(node);
        return newASTNode(AST_COMPOUND, NULL);
    }
    if (!node || node->type != AST_PROCEDURE_CALL || node->left ||
        node->child_count != 2 || !node->token || !node->token->value ||
        (strcasecmp(node->token->value, "include") != 0 &&
         strcasecmp(node->token->value, "exclude") != 0) ||
        lookupProcedure(node->token->value)) {
        return node;
    }
    bool add = strcasecmp(node->token->value, "include") == 0;
    Token *opTok = newToken(add ? TOKEN_PLUS : TOKEN_MINUS, add ? "+" : "-",
                            node->token->line, node->token->column);
    AST *assignNode = newASTNode(AST_ASSIGN, opTok);
    freeToken(opTok);
    AST *setNode = newASTNode(AST_SET, NULL);
    setTypeAST(setNode, TYPE_SET);
    AST *target = node->children[0];
    AST *element = node->children[1];
    node->children[0] = NULL;
    node->children[1] = NULL;
    node->child_count = 0;
    addChild(setNode, element);
    setLeft(assignNode, target);
    setRight(assignNode, setNode);
    freeAST(node);
    return assignNode;
}

/* Moves an argument list's expressions into call's children. */
static void moveArgsIntoCall(AST *call, AST *args) {
    if (args && args->type == AST_COMPOUND) {
        for (int i = 0; i < args->child_count; i++) {
            if (args->children[i]) { args->children[i]->parent = NULL; addChild(call, args->children[i]); }
            args->children[i] = NULL;
        }
        args->child_count = 0;
    }
    if (args) freeAST(args);
}

/* a.Add(1).Add(2);  MakeG()();  box.Fork.Add(5);  as statements: the call
 * just parsed goes on through `.Method(...)`, `.Method` and `(...)`, as in
 * expressions. Before this the parser stopped at the `.`, took it for the
 * program's final one and dropped the rest of the program without a word. */
static AST *parseStatementCallChain(Parser *parser, AST *node) {
    while (node && parser->current_token) {
        if (parser->current_token->type == TOKEN_LPAREN) {
            AST *call = newASTNode(AST_PROCEDURE_CALL, NULL);
            setLeft(call, node);
            node = call;
            eat(parser, TOKEN_LPAREN);
            if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                moveArgsIntoCall(node, exprList(parser));
            }
            if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
                errorParser(parser, "Expected ) after args");
                return node;
            }
            eat(parser, TOKEN_RPAREN);
            continue;
        }
        if (parser->current_token->type == TOKEN_PERIOD) {
            Token *next = peekToken(parser);
            bool member = next && next->type == TOKEN_IDENTIFIER;
            if (next) freeToken(next);
            if (!member) break;
            eat(parser, TOKEN_PERIOD);
            AST *call = newASTNode(AST_PROCEDURE_CALL, parser->current_token);
            eat(parser, TOKEN_IDENTIFIER);
            setLeft(call, node);
            node = call;
            if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
                eat(parser, TOKEN_LPAREN);
                if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                    moveArgsIntoCall(node, exprList(parser));
                }
                if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
                    errorParser(parser, "Expected ) after args");
                    return node;
                }
                eat(parser, TOKEN_RPAREN);
            }
            continue;
        }
        break;
    }
    return node;
}

AST *statement(Parser *parser) {
    if (!parser || !parser->current_token) {
        return newASTNode(AST_NOOP, NULL);
    }
    refuseDeepNesting(parser);
    if (parser->current_token->type == TOKEN_FORWARD) {
        /* Forward := s in a function named Forward: the directive never
         * starts a statement. */
        parser->current_token->type = TOKEN_IDENTIFIER;
    }

    if (parser->current_token->type == TOKEN_IDENTIFIER ||
        parser->current_token->type == TOKEN_LABEL ||
        parser->current_token->type == TOKEN_INTEGER_CONST) {
        Token *lookahead = peekToken(parser);
        bool is_label = (lookahead && lookahead->type == TOKEN_COLON);
        if (lookahead) {
            freeToken(lookahead);
        }
        if (is_label) {
            Token *label_copy = copyToken(parser->current_token);
            if (!label_copy && parser->current_token) {
                pascalParseStop();
            }
            TokenType label_type = parser->current_token->type;
            eat(parser, label_type);
            eat(parser, TOKEN_COLON);

            AST *inner_stmt = NULL;
            if (parser->current_token &&
                !tokenTerminatesStatement(parser->current_token->type)) {
                inner_stmt = statement(parser);
            } else {
                inner_stmt = newASTNode(AST_NOOP, NULL);
            }

            AST *label_node = newLabelStatement(label_copy, inner_stmt);
            freeToken(label_copy);
            return label_node;
        }
    }

    AST *node = NULL; // Initialize node

    switch (parser->current_token->type) {
        case TOKEN_VAR: {
            Token *var_tok = copyToken(parser->current_token);
            eat(parser, TOKEN_VAR);
            node = varDeclaration(parser, parser->current_unit_name_context == NULL);
            if (node && node->type == AST_COMPOUND && var_tok) {
                node->token = copyToken(var_tok);
                node->is_global_scope = true; // Transparent declaration wrapper; do not open a nested runtime scope.
            }
            if (var_tok) {
                freeToken(var_tok);
            }
            break;
        }

        case TOKEN_BEGIN:
            // Compound statement (BEGIN ... END)
            node = compoundStatement(parser);
            // compoundStatement handles its own END token.
            break; // No semicolon needed after END

        case TOKEN_LABEL:
        case TOKEN_IDENTIFIER: {
            AST *lval_or_proc_id = lvalue(parser); // Parses identifier, field access, array access

            if (!lval_or_proc_id) {
                // lvalue should call errorParser internally if it fails syntactically
                // If it returns NULL for other reasons, that's an issue.
                fprintf(stderr, "Error: lvalue() returned NULL unexpectedly after identifier.\n");
                node = newASTNode(AST_NOOP, NULL); // Error recovery node
                break; // Exit case
            }

            // Check for assignment first
            if (parser->current_token->type == TOKEN_ASSIGN ||
                parser->current_token->type == TOKEN_PLUS_EQUAL ||
                parser->current_token->type == TOKEN_MINUS_EQUAL ||
                parser->current_token->type == TOKEN_MUL_EQUAL ||
                parser->current_token->type == TOKEN_SLASH_EQUAL ||
                parser->current_token->type == TOKEN_PERCENT_EQUAL) {
                // --- Assignment Statement ---
                node = assignmentStatement(parser, lval_or_proc_id); // assignmentStatement handles := and RHS
                                                                     // It will use lval_or_proc_id as is (e.g. AST_VARIABLE or AST_FIELD_ACCESS for LHS)
            }
            // Check if it's a procedure or function call context
            else if (lval_or_proc_id->type == AST_VARIABLE || lval_or_proc_id->type == AST_FIELD_ACCESS) {
                bool has_args = (parser->current_token->type == TOKEN_LPAREN);
                AST *proc_call_node_to_use = NULL;

                if (has_args) {
                    // Call with arguments: proc(...) or unit.proc(...)
                    // Modify the existing lval_or_proc_id node to become the procedure call node.
                    lval_or_proc_id->type = AST_PROCEDURE_CALL;
                    // If lval_or_proc_id was AST_FIELD_ACCESS, its 'left' (unit) and 'token' (proc) are preserved.
                    // If it was AST_VARIABLE, its 'token' (proc) is preserved, 'left' is likely NULL.
                    proc_call_node_to_use = lval_or_proc_id;
                } else {
                    // Parameter-less call: proc; or unit.proc;
                    // Create a new AST_PROCEDURE_CALL node.
                    if (lval_or_proc_id->type == AST_VARIABLE) {
                        Token* name_token_copy = copyToken(lval_or_proc_id->token);
                        if (!name_token_copy) { /* Malloc error */ freeAST(lval_or_proc_id); pascalParseStop(); }
                        proc_call_node_to_use = newASTNode(AST_PROCEDURE_CALL, name_token_copy);
                        if (!proc_call_node_to_use) { /* Malloc error */ freeToken(name_token_copy); freeAST(lval_or_proc_id); pascalParseStop(); }
                        freeToken(name_token_copy); // newASTNode made its own copy
                        freeAST(lval_or_proc_id);   // Free the original AST_VARIABLE node
                    } else { // lval_or_proc_id->type == AST_FIELD_ACCESS
                        Token* proc_name_token_copy = copyToken(lval_or_proc_id->token); // Token for "proc"
                        if (!proc_name_token_copy) { /* Malloc error */ freeAST(lval_or_proc_id); pascalParseStop(); }

                        proc_call_node_to_use = newASTNode(AST_PROCEDURE_CALL, proc_name_token_copy);
                        if (!proc_call_node_to_use) { /* Malloc error */ freeToken(proc_name_token_copy); freeAST(lval_or_proc_id); pascalParseStop(); }
                        freeToken(proc_name_token_copy); // newASTNode made its own copy

                        // Transfer the unit qualifier (left child) from AST_FIELD_ACCESS
                        if (lval_or_proc_id->left) {
                            proc_call_node_to_use->left = lval_or_proc_id->left; // Transfer ownership
                            if (proc_call_node_to_use->left) { // Should always be true if lval_or_proc_id->left was non-NULL
                                 proc_call_node_to_use->left->parent = proc_call_node_to_use;
                            }
                            lval_or_proc_id->left = NULL; // Nullify in original to prevent double free
                        }
                        freeAST(lval_or_proc_id); // Free the original AST_FIELD_ACCESS node (its token is copied, its left child is moved or was NULL)
                    }
                }

                // Parse arguments if present (has_args == true)
                if (has_args) {
                    eat(parser, TOKEN_LPAREN); // Consume '('
                    if (parser->current_token->type != TOKEN_RPAREN) {
                        bool isStrCall = false;
                        bool isWriteStrCall = false;
                        if (proc_call_node_to_use && proc_call_node_to_use->token && proc_call_node_to_use->token->value) {
                            isStrCall = (strcasecmp(proc_call_node_to_use->token->value, "str") == 0);
                            isWriteStrCall = !proc_call_node_to_use->left &&
                                             strcasecmp(proc_call_node_to_use->token->value, "writestr") == 0;
                        }

                        AST* args_compound = isStrCall ? parseStrArgumentList(parser)
                                           : isWriteStrCall ? parseWriteStrArgumentList(parser)
                                           : exprList(parser); // Parse arguments; exprList returns an AST_COMPOUND node

                        // Argument Transfer Logic (same as your original, applied to proc_call_node_to_use)
                        if (args_compound && args_compound->type == AST_COMPOUND && args_compound->child_count > 0) {
                            #ifdef DEBUG
                            fprintf(stderr, "[DEBUG PARSER STMT] Transferring %d children from args %p to proc_call %p\n",
                                    args_compound->child_count, (void*)args_compound, (void*)proc_call_node_to_use);
                            #endif
                            proc_call_node_to_use->children = args_compound->children;
                            proc_call_node_to_use->child_count = args_compound->child_count;
                            proc_call_node_to_use->child_capacity = args_compound->child_capacity; // Also copy capacity
                            astTakeDepth(proc_call_node_to_use, args_compound);
                            args_compound->children = NULL; args_compound->child_count = 0; args_compound->child_capacity = 0;
                            for(int i=0; i < proc_call_node_to_use->child_count; i++) {
                                if(proc_call_node_to_use->children[i]) {
                                    proc_call_node_to_use->children[i]->parent = proc_call_node_to_use;
                                }
                            }
                        } else { // args_compound was NULL or empty
                            proc_call_node_to_use->children = NULL;
                            proc_call_node_to_use->child_count = 0;
                            proc_call_node_to_use->child_capacity = 0;
                            #ifdef DEBUG
                            if(args_compound) fprintf(stderr, "[DEBUG PARSER STMT] Args node existed but was empty or not compound for proc_call %p\n", (void*)proc_call_node_to_use);
                            else fprintf(stderr, "[DEBUG PARSER STMT] exprList returned NULL for proc_call %p\n", (void*)proc_call_node_to_use);
                            #endif
                        }
                        if(args_compound) freeAST(args_compound); // Free the AST_COMPOUND wrapper
                    } else { // Empty argument list '()'
                        proc_call_node_to_use->children = NULL;
                        proc_call_node_to_use->child_count = 0;
                        proc_call_node_to_use->child_capacity = 0;
                    }
                    eat(parser, TOKEN_RPAREN); // Consume ')'
                } else { // No arguments (parameter-less call that was not AST_VARIABLE initially, or AST_VARIABLE that's now AST_PROCEDURE_CALL)
                    proc_call_node_to_use->children = NULL;
                    proc_call_node_to_use->child_count = 0;
                    proc_call_node_to_use->child_capacity = 0;
                }
                /* LongInt(x) := v, TRec(x).a := v, TArr(x)[i] := v: an
                 * assignment to a typecast variable (an untyped parameter's
                 * usual use). */
                bool castTarget = false;
                if (has_args && parser->current_token && proc_call_node_to_use &&
                    !proc_call_node_to_use->left && proc_call_node_to_use->child_count == 1 &&
                    proc_call_node_to_use->token && proc_call_node_to_use->token->value &&
                    !lookupProcedure(proc_call_node_to_use->token->value) &&
                    (lookupType(proc_call_node_to_use->token->value) ||
                     (lookupBuiltinPascalTypeName(proc_call_node_to_use->token->value) != TYPE_UNKNOWN &&
                      lookupBuiltinPascalTypeName(proc_call_node_to_use->token->value) != TYPE_VOID))) {
                    TokenType tt = parser->current_token->type;
                    castTarget = tt == TOKEN_ASSIGN || tt == TOKEN_PLUS_EQUAL || tt == TOKEN_MINUS_EQUAL ||
                                 tt == TOKEN_MUL_EQUAL || tt == TOKEN_SLASH_EQUAL || tt == TOKEN_PERIOD ||
                                 tt == TOKEN_LBRACKET;
                }
                if (!castTarget && has_args && parser->current_token &&
                    (parser->current_token->type == TOKEN_PERIOD ||
                     parser->current_token->type == TOKEN_LPAREN)) {
                    pascalApplyDefaultArguments(parser, proc_call_node_to_use);
                    node = parseStatementCallChain(parser, proc_call_node_to_use);
                    break;
                }
                if (has_args && parser->current_token && (castTarget || parser->current_token->type == TOKEN_CARET)) {
                    /* PWord(@b[i])^ := v: a typecast (or a call) dereferenced
                     * and assigned to. */
                    AST *target = parsePostfixSelectors(parser, proc_call_node_to_use);
                    if (parser->current_token &&
                        (parser->current_token->type == TOKEN_ASSIGN ||
                         parser->current_token->type == TOKEN_PLUS_EQUAL ||
                         parser->current_token->type == TOKEN_MINUS_EQUAL ||
                         parser->current_token->type == TOKEN_MUL_EQUAL ||
                         parser->current_token->type == TOKEN_SLASH_EQUAL)) {
                        node = assignmentStatement(parser, target);
                    } else if (target && target->type == AST_FIELD_ACCESS && target->token &&
                               (!parser->current_token ||
                                parser->current_token->type == TOKEN_LPAREN ||
                                parser->current_token->type == TOKEN_SEMICOLON ||
                                parser->current_token->type == TOKEN_END ||
                                parser->current_token->type == TOKEN_ELSE ||
                                parser->current_token->type == TOKEN_UNTIL)) {
                        /* bank.At(3)^.Deposit(5): a method of the record a
                         * call's pointer result points to. */
                        AST *call = newASTNode(AST_PROCEDURE_CALL, target->token);
                        AST *recv = target->left;
                        target->left = NULL;
                        setLeft(call, recv);
                        freeAST(target);
                        if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
                            eat(parser, TOKEN_LPAREN);
                            if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                                moveArgsIntoCall(call, exprList(parser));
                            }
                            eat(parser, TOKEN_RPAREN);
                        }
                        node = parseStatementCallChain(parser, call);
                    } else {
                        errorParser(parser, "Expected ':=' after a dereferenced typecast");
                        freeAST(target);
                        node = newASTNode(AST_NOOP, NULL);
                    }
                    break;
                }
                pascalApplyDefaultArguments(parser, proc_call_node_to_use);
                node = pascalRewriteWriteStr(parser, proc_call_node_to_use);
                if (node == proc_call_node_to_use)
                    node = pascalRewriteIncludeExclude(parser, proc_call_node_to_use);
            }
            // Indirect call statement through a procedure-pointer expression held in
            // an array element, e.g. Pending[I]();  The callee expression becomes the
            // call node's 'left' with a NULL token — the compiler's indirect-call path
            // (PROC_CALL_INDIRECT) compiles that shape.
            else if (lval_or_proc_id->type == AST_ARRAY_ACCESS &&
                     parser->current_token->type == TOKEN_LPAREN) {
                AST *call = newASTNode(AST_PROCEDURE_CALL, NULL);
                if (!call) { /* Malloc error */ freeAST(lval_or_proc_id); pascalParseStop(); }
                setLeft(call, lval_or_proc_id);

                eat(parser, TOKEN_LPAREN); // Consume '('
                if (parser->current_token->type != TOKEN_RPAREN) {
                    AST* args_compound = exprList(parser);
                    if (args_compound && args_compound->type == AST_COMPOUND && args_compound->child_count > 0) {
                        call->children = args_compound->children;
                        call->child_count = args_compound->child_count;
                        call->child_capacity = args_compound->child_capacity;
                        astTakeDepth(call, args_compound);
                        args_compound->children = NULL; args_compound->child_count = 0; args_compound->child_capacity = 0;
                        for (int i = 0; i < call->child_count; i++) {
                            if (call->children[i]) call->children[i]->parent = call;
                        }
                    }
                    if (args_compound) freeAST(args_compound);
                }
                eat(parser, TOKEN_RPAREN); // Consume ')'
                node = call;
            }
            // Error: If it's not an assignment and not a recognizable procedure/function call
            // This means lvalue() returned something like AST_ARRAY_ACCESS that isn't being called or assigned to.
            else {
                char error_msg[256]; // Increased buffer size
                const char* lval_desc = "<unknown_lvalue_structure>";
                char lval_desc_buf[128];
                if (lval_or_proc_id->token && lval_or_proc_id->token->value) {
                    lval_desc = lval_or_proc_id->token->value;
                } else if (lval_or_proc_id->left && lval_or_proc_id->left->token && lval_or_proc_id->left->token->value) {
                    // Attempt to get a more descriptive name for complex lvalues like array access
                    snprintf(lval_desc_buf, sizeof(lval_desc_buf), "%s[...]", lval_or_proc_id->left->token->value);
                    lval_desc = lval_desc_buf;
                }

                snprintf(error_msg, sizeof(error_msg),
                         "Expression starting with '%s' (type %s) cannot be used as a statement here (followed by '%s')",
                         pscalPlainName(lval_desc),
                         astTypeToString(lval_or_proc_id->type),
                         tokenTypeToString(parser->current_token->type));
                errorParser(parser, error_msg);
                freeAST(lval_or_proc_id); // Free the invalid lvalue node
                node = newASTNode(AST_NOOP, NULL); // Return NOOP for error recovery
            }

            #ifdef DEBUG
            // Enhanced debug print
            if(node) {
                const char* node_name_part = NULL;
                const char* node_qualifier_part = NULL;
                if (node->token && node->token->value) {
                    node_name_part = node->token->value;
                }
                if (node->left && node->left->type == AST_VARIABLE && node->left->token && node->left->token->value) {
                    node_qualifier_part = node->left->token->value;
                }

                fprintf(stderr, "[DEBUG PARSER STMT] Leaving TOKEN_IDENTIFIER case. Node %p: type=%s", (void*)node, astTypeToString(node->type));
                if (node_qualifier_part) fprintf(stderr, ", qualifier='%s'", node_qualifier_part);
                if (node_name_part) fprintf(stderr, ", name/token='%s'", node_name_part);
                fprintf(stderr, ", child_count=%d, children_ptr=%p\n", node->child_count, (void*)node->children);
            } else {
                fprintf(stderr, "[DEBUG PARSER STMT] Leaving TOKEN_IDENTIFIER case with NULL node.\n");
            }
            #endif
            break; // End case TOKEN_IDENTIFIER
        }
        // --- Cases for specific statement keywords ---
        case TOKEN_IF:
            node = ifStatement(parser);
            // IF handles its structure internally.
            break;
        case TOKEN_WHILE:
            node = whileStatement(parser);
            // WHILE handles its structure internally.
            break;
        case TOKEN_FOR:
            node = forStatement(parser);
            // FOR handles its structure internally.
            break;
        case TOKEN_REPEAT:
            node = repeatStatement(parser);
            // REPEAT handles its structure internally.
            break;
        case TOKEN_TRY:
            node = tryStatement(parser);
            break;
        case TOKEN_RAISE:
            node = raiseStatement(parser);
            break;
        case TOKEN_WITH:
            node = withStatement(parser);
            break;
        case TOKEN_CASE:
            node = caseStatement(parser);
            // CASE handles its structure internally.
            break;
        case TOKEN_WRITE:
            node = writeStatement(parser); // Parses WRITE (...)
            // *** Semicolon check REMOVED from here ***
            break;
        case TOKEN_WRITELN:
            node = writelnStatement(parser); // Parses WRITELN (...)
            // *** Semicolon check REMOVED from here ***
            break;
        case TOKEN_READ:
             node = readStatement(parser); // Parses READ (...)
             // *** Semicolon check REMOVED from here ***
             break;
        case TOKEN_READLN:
             node = readlnStatement(parser); // Parses READLN (...)
             // *** Semicolon check REMOVED from here ***
             break;
        case TOKEN_SPAWN:
            node = spawnStatement(parser);
            break;
        case TOKEN_JOIN:
            node = joinStatement(parser);
            break;
        case TOKEN_GOTO: {
            eat(parser, TOKEN_GOTO);
            if (!parser->current_token ||
                (!tokenIsIdentifierLike(parser->current_token) &&
                 parser->current_token->type != TOKEN_INTEGER_CONST)) {
                errorParser(parser, "Expected label after GOTO");
                return newASTNode(AST_NOOP, NULL);
            }
            Token *target_copy = copyToken(parser->current_token);
            if (!target_copy && parser->current_token) {
                pascalParseStop();
            }
            TokenType target_type = parser->current_token->type;
            eat(parser, target_type);
            node = newGotoStatement(target_copy);
            freeToken(target_copy);
            break;
        }
        case TOKEN_BREAK:
            eat(parser, TOKEN_BREAK); // Consume BREAK keyword
            node = newASTNode(AST_BREAK, NULL);
            // *** Semicolon check REMOVED from here ***
            break;

        case TOKEN_CONTINUE:
            eat(parser, TOKEN_CONTINUE);
            node = newASTNode(AST_CONTINUE, NULL);
            break;

        case TOKEN_SEMICOLON: // Empty statement ';'
            eat(parser, TOKEN_SEMICOLON);
            node = newASTNode(AST_NOOP, NULL); // Represent as NOOP
            break; // No semicolon needed after an empty statement

        case TOKEN_ELSE:
            errorOrphanElse(parser);
            node = newASTNode(AST_NOOP, NULL);
            break;

        case TOKEN_LPAREN: { /* (p + 1)^ := 'x', (r).Show */
            AST *target = factor(parser);
            TokenType next = parser->current_token ? parser->current_token->type : TOKEN_UNKNOWN;
            if (target && target->type == AST_PROCEDURE_CALL) {
                node = target;
            } else if (target && (next == TOKEN_ASSIGN || next == TOKEN_PLUS_EQUAL || next == TOKEN_MINUS_EQUAL ||
                                  next == TOKEN_MUL_EQUAL || next == TOKEN_SLASH_EQUAL ||
                                  next == TOKEN_PERCENT_EQUAL) &&
                       (target->type == AST_VARIABLE || target->type == AST_DEREFERENCE ||
                        target->type == AST_FIELD_ACCESS || target->type == AST_ARRAY_ACCESS)) {
                node = assignmentStatement(parser, target);
            } else {
                errorParserHere(parser, "a statement that begins with '(' has to assign to what the parentheses lead to, "
                                        "as in (p + 1)^ := x");
                node = newASTNode(AST_NOOP, NULL);
            }
            break;
        }

        default:
            // Error for unexpected token starting a statement.
            errorParser(parser, "Unexpected token starting statement");
            node = newASTNode(AST_NOOP, NULL);
            break; // Exit switch
    } // End switch

    #ifdef DEBUG
    if (dumpExec && node) debugAST(node, 0); // Optional debug dump
    #endif
    return node;
} // End statement()

// Parameter renamed to parsedLValue
// assignmentStatement: Calls expression
AST *assignmentStatement(Parser *parser, AST *parsedLValue) {
    if (!parser || !parsedLValue) {
        return newASTNode(AST_NOOP, NULL);
    }

    if (!parser->current_token) {
        errorParser(parser, "Expected assignment operator");
        return newASTNode(AST_NOOP, NULL);
    }

    TokenType opType = parser->current_token->type;
    if (opType != TOKEN_ASSIGN &&
        opType != TOKEN_PLUS_EQUAL &&
        opType != TOKEN_MINUS_EQUAL &&
        opType != TOKEN_MUL_EQUAL &&
        opType != TOKEN_SLASH_EQUAL &&
        opType != TOKEN_PERCENT_EQUAL) {
        errorParser(parser, "Expected assignment operator");
        return newASTNode(AST_NOOP, NULL);
    }

    int opLine = parser->current_token->line;
    int opColumn = parser->current_token->column;

    eat(parser, opType);

    AST *rhs = expression(parser);
    if (!rhs || rhs->type == AST_NOOP) {
        errorParser(parser, "Expected expression after assignment");
        return newASTNode(AST_NOOP, NULL);
    }

    /* p := GetMem(n) / AllocMem(n): a PSCAL pointer addresses a value, so the
     * allocation takes its type from p, as New(p) does: GetMem(p, n). */
    if (opType == TOKEN_ASSIGN && rhs->type == AST_PROCEDURE_CALL && !rhs->left &&
        rhs->child_count == 1 && rhs->token && rhs->token->value &&
        (strcasecmp(rhs->token->value, "getmem") == 0 ||
         strcasecmp(rhs->token->value, "allocmem") == 0) &&
        !lookupProcedure(rhs->token->value)) {
        AST *size = rhs->children[0];
        rhs->children[0] = NULL;
        rhs->child_count = 0;
        addChild(rhs, parsedLValue);
        addChild(rhs, size);
        setTypeAST(rhs, TYPE_VOID);
        return rhs;
    }

    if (opType == TOKEN_ASSIGN) {
        AST *assignNode = newASTNode(AST_ASSIGN, NULL);
        setLeft(assignNode, parsedLValue);
        setRight(assignNode, rhs);
        return assignNode;
    }

    TokenType compoundType = TOKEN_UNKNOWN;
    const char *compoundLexeme = NULL;
    switch (opType) {
        case TOKEN_PLUS_EQUAL:
            compoundType = TOKEN_PLUS;
            compoundLexeme = "+";
            break;
        case TOKEN_MINUS_EQUAL:
            compoundType = TOKEN_MINUS;
            compoundLexeme = "-";
            break;
        case TOKEN_MUL_EQUAL:
            compoundType = TOKEN_MUL;
            compoundLexeme = "*";
            break;
        case TOKEN_SLASH_EQUAL:
            compoundType = TOKEN_SLASH;
            compoundLexeme = "/";
            break;
        case TOKEN_PERCENT_EQUAL:
            compoundType = TOKEN_MOD;
            compoundLexeme = "mod";
            break;
        default:
            errorParser(parser, "Expected assignment operator");
            freeAST(rhs);
            return newASTNode(AST_NOOP, NULL);
    }

    Token *compoundToken = newToken(compoundType, compoundLexeme, opLine, opColumn);
    AST *assignNode = newASTNode(AST_ASSIGN, compoundToken);
    freeToken(compoundToken);
    setLeft(assignNode, parsedLValue);
    setRight(assignNode, rhs);
    return assignNode;
}

// procedureCall: Calls exprList (which calls expression)
AST *procedureCall(Parser *parser) {
    // Assumes current token is the procedure identifier
    if (!currentTokenIsIdentifierLike(parser)) {
        errorParser(parser, "Expected procedure identifier");
        return newASTNode(AST_NOOP, NULL);
    }
    TokenType proc_token_type = parser->current_token->type;
    AST *node = newASTNode(AST_PROCEDURE_CALL, parser->current_token);
    eat(parser, proc_token_type);
    if(parser->current_token && parser->current_token->type==TOKEN_LPAREN){
        eat(parser,TOKEN_LPAREN); AST* args=NULL;
        if(parser->current_token && parser->current_token->type!=TOKEN_RPAREN) args=exprList(parser); // <<< exprList uses expression()
        if(!args && parser->current_token && parser->current_token->type != TOKEN_RPAREN){errorParser(parser,"Bad arg list"); return node;} // Error if exprList failed
        if(!parser->current_token || parser->current_token->type != TOKEN_RPAREN){errorParser(parser,"Exp )"); return node;} eat(parser,TOKEN_RPAREN);
        // Argument transfer logic (keep existing)
        if(args && args->child_count>0){node->children=args->children;node->child_count=args->child_count; node->child_capacity=args->child_capacity; args->children=NULL;args->child_count=0; args->child_capacity=0; for(int i=0;i<node->child_count;i++)if(node->children[i])node->children[i]->parent=node;}
        else {node->children=NULL;node->child_count=0; node->child_capacity=0;}
        if(args)freeAST(args); // Use freeAST
    } else {node->children=NULL;node->child_count=0; node->child_capacity=0;}
    pascalApplyDefaultArguments(parser, node);

    return pascalRewriteIncludeExclude(parser, node);
}

/* The statement after THEN or DO, which may be empty: `while Busy do;`. */
static AST *controlledStatement(Parser *parser) {
    Token *tok = parser->current_token;
    if (tok && (tok->type == TOKEN_SEMICOLON || tok->type == TOKEN_END || tok->type == TOKEN_ELSE ||
                tok->type == TOKEN_UNTIL)) {
        return newASTNode(AST_COMPOUND, NULL);
    }
    return statement(parser);
}

AST *ifStatement(Parser *parser) {
    eat(parser,TOKEN_IF); AST* c=expression(parser); // <<< Use expression()
    if(!c || c->type==AST_NOOP){errorParser(parser,"Exp cond"); return NULL;}
    if(!parser->current_token || parser->current_token->type!=TOKEN_THEN){errorParser(parser,"Exp THEN"); freeAST(c); return NULL;} eat(parser,TOKEN_THEN);
    AST* t=controlledStatement(parser); if(!t || t->type==AST_NOOP){errorParser(parser,"Exp THEN stmt"); freeAST(c); return NULL;}
    AST* n=newASTNode(AST_IF,NULL); setLeft(n,c); setRight(n,t);
    if(parser->current_token && parser->current_token->type==TOKEN_ELSE){eat(parser,TOKEN_ELSE); AST* e=controlledStatement(parser); if(!e){errorParser(parser,"Exp ELSE stmt");} setExtra(n,e);}
    return n;
}

AST *whileStatement(Parser *parser) {
    eat(parser,TOKEN_WHILE); AST* c=expression(parser); // <<< Use expression()
    if(!c || c->type==AST_NOOP){errorParser(parser,"Exp cond"); return NULL;}
    if(!parser->current_token || parser->current_token->type!=TOKEN_DO){errorParser(parser,"Exp DO"); freeAST(c); return NULL;} eat(parser,TOKEN_DO);
    AST* b=controlledStatement(parser); if(!b || b->type==AST_NOOP){errorParser(parser,"Exp DO stmt"); freeAST(c); return NULL;}
    AST* n=newASTNode(AST_WHILE,NULL); setLeft(n,c); setRight(n,b); return n;
}

// parseCaseLabels: Calls expression
AST *parseCaseLabels(Parser *parser) {
    AST *labels = newASTNode(AST_COMPOUND, NULL);
    while (1) {
        AST *label = NULL;
        AST *start = expression(parser); // <<< Use expression()
        if (!start || start->type == AST_NOOP) { errorParser(parser, "Exp expr for case label"); break; }
        if (parser->current_token && parser->current_token->type == TOKEN_DOTDOT) {
            eat(parser, TOKEN_DOTDOT);
            AST *end = expression(parser); // <<< Use expression()
            if (!end || end->type == AST_NOOP) { errorParser(parser, "Exp expr after .."); freeAST(start); break; }
            label = newASTNode(AST_SUBRANGE, NULL); setLeft(label, start); setRight(label, end);
        } else { label = start; } // Single label
        addChild(labels, label);
        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) eat(parser, TOKEN_COMMA);
        else break;
    }
    if (labels->child_count == 1) { AST *s=labels->children[0]; s->parent=NULL; free(labels->children); free(labels); return s;} // Simplify
    else if (labels->child_count == 0) { freeAST(labels); return newASTNode(AST_NOOP, NULL);} // Handle empty
    return labels;
}

static bool tokenCanStartCaseLabel(Token *tok) {
    if (!tok) {
        return false;
    }

    switch (tok->type) {
        case TOKEN_IDENTIFIER:
        case TOKEN_INTEGER_CONST:
        case TOKEN_REAL_CONST:
        case TOKEN_STRING_CONST:
        case TOKEN_HEX_CONST:
        case TOKEN_TRUE:
        case TOKEN_FALSE:
        case TOKEN_PLUS:
        case TOKEN_MINUS:
            return true;
        default:
            return false;
    }
}

static bool parserAtNextCaseBranch(Parser *parser) {
    if (!parser || !parser->current_token || !tokenCanStartCaseLabel(parser->current_token)) {
        return false;
    }

    // A case branch is a constant-expression label list terminated by ':'
    // at bracket depth 0 (e.g. "-1:", "Ord('q'), Ord('Q'):", "-2..-1:").
    // A statement instead reaches ':=', ';', 'end', 'else', etc. first.
    // Scan raw tokens ahead until one of those decides it.
    Lexer backupLexerState = *(parser->lexer);
    bool is_branch = false;
    int depth = 0;
    for (int scanned = 0; scanned < 64; scanned++) {
        Token *tok = getNextToken(parser->lexer);
        if (!tok) break;
        TokenType t = tok->type;
        freeToken(tok);
        if (t == TOKEN_LPAREN || t == TOKEN_LBRACKET) {
            depth++;
        } else if (t == TOKEN_RPAREN || t == TOKEN_RBRACKET) {
            if (--depth < 0) break;
        } else if (depth == 0) {
            if (t == TOKEN_COLON) { is_branch = true; break; }
            if (t == TOKEN_ASSIGN || t == TOKEN_SEMICOLON ||
                t == TOKEN_END || t == TOKEN_ELSE || t == TOKEN_BEGIN ||
                t == TOKEN_THEN || t == TOKEN_DO || t == TOKEN_OF ||
                t == TOKEN_EOF) {
                break;
            }
        }
    }
    *(parser->lexer) = backupLexerState;
    return is_branch;
}

static AST *parseCaseBranchStatement(Parser *parser) {
    if (!parser) {
        return NULL;
    }

    AST *first = statement(parser);
    if (!first) {
        return NULL;
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_SEMICOLON) {
        return first;
    }

    AST *compound = newASTNode(AST_COMPOUND, NULL);
    if (first->type != AST_NOOP) {
        addChild(compound, first);
    } else {
        freeAST(first);
    }

    while (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
        eat(parser, TOKEN_SEMICOLON);
        if (!parser->current_token ||
            parser->current_token->type == TOKEN_ELSE ||
            parser->current_token->type == TOKEN_END ||
            parserAtNextCaseBranch(parser)) {
            break;
        }

        AST *next_stmt = statement(parser);
        if (!next_stmt) {
            errorParser(parser, "Exp stmt after ; in case branch");
            freeAST(compound);
            return NULL;
        }
        if (next_stmt->type != AST_NOOP) {
            addChild(compound, next_stmt);
        } else {
            freeAST(next_stmt);
        }
    }

    if (compound->child_count == 0) {
        freeAST(compound);
        return newASTNode(AST_NOOP, NULL);
    }
    if (compound->child_count == 1) {
        AST *single = compound->children[0];
        single->parent = NULL;
        free(compound->children);
        compound->children = NULL;
        compound->child_count = 0;
        compound->child_capacity = 0;
        freeAST(compound);
        return single;
    }
    return compound;
}

AST *caseStatement(Parser *parser) {
    eat(parser,TOKEN_CASE); AST* ce=expression(parser); // <<< Use expression()
    if(!ce || ce->type==AST_NOOP){errorParser(parser,"Exp CASE expr"); return NULL;}
    AST* n=newASTNode(AST_CASE,NULL); setLeft(n,ce);
    if(!parser->current_token || parser->current_token->type!=TOKEN_OF){errorParser(parser,"Exp OF"); return n;} eat(parser,TOKEN_OF);
    while(parser->current_token && parser->current_token->type!=TOKEN_ELSE && parser->current_token->type!=TOKEN_END){
        AST* br=newASTNode(AST_CASE_BRANCH,NULL);
        AST* lbls = parseCaseLabels(parser); // <<< Calls expression() internally
        if(!lbls || lbls->type==AST_NOOP){errorParser(parser,"Bad case labels"); freeAST(br); break;} setLeft(br,lbls);
        if(!parser->current_token || parser->current_token->type!=TOKEN_COLON){errorParser(parser,"Exp :"); freeAST(br); break;} eat(parser,TOKEN_COLON);
        AST* stmt = parseCaseBranchStatement(parser); if(!stmt){errorParser(parser,"Exp stmt after :"); freeAST(br); break;} setRight(br,stmt); addChild(n,br);
        if (stmt->type == AST_NOOP) continue;
        if(parser->current_token &&
           parser->current_token->type!=TOKEN_ELSE &&
           parser->current_token->type!=TOKEN_END &&
           !parserAtNextCaseBranch(parser)) {
            break;
        }
    }
    /* The else part is a statement list up to the END, as
     * in Free Pascal: `else a := 1; b := 2; end`. */
    if(parser->current_token && parser->current_token->type==TOKEN_ELSE){
        eat(parser,TOKEN_ELSE);
        AST *elseBody = newASTNode(AST_COMPOUND, NULL);
        while (parser->current_token && parser->current_token->type != TOKEN_END) {
            if (parser->current_token->type == TOKEN_SEMICOLON) { eat(parser, TOKEN_SEMICOLON); continue; }
            AST *elsestmt = statement(parser);
            if (!elsestmt) { errorParser(parser, "Exp ELSE stmt"); break; }
            if (elsestmt->type != AST_NOOP) addChild(elseBody, elsestmt); else freeAST(elsestmt);
            if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) eat(parser, TOKEN_SEMICOLON);
            else break;
        }
        if (elseBody->child_count == 1) {
            AST *single = elseBody->children[0];
            single->parent = NULL;
            free(elseBody->children);
            elseBody->children = NULL;
            elseBody->child_count = 0;
            elseBody->child_capacity = 0;
            freeAST(elseBody);
            setExtra(n, single);
        } else {
            setExtra(n, elseBody);
        }
    }
    if(!parser->current_token || parser->current_token->type!=TOKEN_END){errorParser(parser,"Exp END"); return n;} eat(parser,TOKEN_END); return n;
}

AST *repeatStatement(Parser *parser) {
    eat(parser,TOKEN_REPEAT); AST* b=newASTNode(AST_COMPOUND,NULL);
    while(1){
        if(!parser->current_token){errorParser(parser,"EOF in REPEAT"); break;}
        if(parser->current_token->type==TOKEN_UNTIL) break;
        while(parser->current_token && parser->current_token->type==TOKEN_SEMICOLON) eat(parser,TOKEN_SEMICOLON);
        if(!parser->current_token || parser->current_token->type==TOKEN_UNTIL) break;
        AST* s=statement(parser); if(s&&s->type!=AST_NOOP)addChild(b,s); else if(!s){errorParser(parser,"Bad REPEAT stmt"); break;}
        if(parser->current_token && parser->current_token->type==TOKEN_SEMICOLON) eat(parser,TOKEN_SEMICOLON);
        else if(!parser->current_token || parser->current_token->type!=TOKEN_UNTIL){/*Allow missing semi*/}
    }
    if(!parser->current_token || parser->current_token->type!=TOKEN_UNTIL){errorParser(parser,"Exp UNTIL"); return b;} eat(parser,TOKEN_UNTIL);
    AST* c=expression(parser); // <<< Use expression()
    if(!c || c->type == AST_NOOP){errorParser(parser,"Exp UNTIL cond"); freeAST(b); return NULL;}
    AST* n=newASTNode(AST_REPEAT,NULL); setLeft(n,b); setRight(n,c); return n;
}

AST *forStatement(Parser *parser) {
    eat(parser,TOKEN_FOR);

    bool declares_inline_var = false;
    Token* lvt = NULL;
    AST* lvn = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_VAR) {
        if (parser->routine_depth <= 0) {
            errorParser(parser, "FOR VAR loop variables are only supported inside procedures and functions");
            return NULL;
        }
        declares_inline_var = true;
        eat(parser, TOKEN_VAR);
    }

    if (declares_inline_var) {
        lvt = copyToken(parser->current_token);
        if (!lvt || lvt->type != TOKEN_IDENTIFIER) {
            errorParser(parser, "Exp loop var");
            if (lvt) freeToken(lvt);
            return NULL;
        }
        declareName(parser, lvt, NAMES_VALUE);
        eat(parser, TOKEN_IDENTIFIER);
        lvn = newASTNode(AST_VARIABLE, lvt);
    } else {
        lvn = lvalue(parser);
        if (!lvn || lvn->type == AST_NOOP) {
            errorParser(parser, "Exp loop var");
            freeAST(lvn);
            return NULL;
        }
    }

    /* `for x in c do`: every element of an array, every member of a set or
     * every character of a string, in order. The semantic pass lowers it to
     * an ordinary counted loop once c's type is known. */
    if (parser->current_token && parser->current_token->type == TOKEN_IN) {
        if (declares_inline_var) {
            errorParser(parser, "FOR ... IN needs a declared loop variable, not FOR VAR");
            freeAST(lvn);
            if (lvt) freeToken(lvt);
            return NULL;
        }
        if (lvn->type != AST_VARIABLE) {
            errorParser(parser, "FOR ... IN needs a plain variable as its loop variable");
            freeAST(lvn);
            return NULL;
        }
        eat(parser, TOKEN_IN);
        AST *collection = expression(parser);
        if (!collection || collection->type == AST_NOOP) {
            errorParser(parser, "Expected an array, a set or a string after IN");
            freeAST(lvn);
            return NULL;
        }
        if (!parser->current_token || parser->current_token->type != TOKEN_DO) {
            errorParser(parser, "Exp DO");
            freeAST(lvn); freeAST(collection);
            return NULL;
        }
        eat(parser, TOKEN_DO);
        AST *inBody = controlledStatement(parser);
        if (!inBody) {
            errorParser(parser, "Exp body");
            freeAST(lvn); freeAST(collection);
            return NULL;
        }
        AST *forIn = newASTNode(AST_FOR_IN, NULL);
        addChild(forIn, lvn);
        setLeft(forIn, collection);
        setExtra(forIn, inBody);
        return forIn;
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_ASSIGN) {
        errorParser(parser, "Exp :=");
        freeAST(lvn);
        if (lvt) freeToken(lvt);
        return NULL;
    }
    eat(parser, TOKEN_ASSIGN);

    AST* se = expression(parser); // <<< Use expression() for start
    if (!se || se->type == AST_NOOP) {
        errorParser(parser, "Exp start expr");
        freeAST(lvn);
        if (lvt) freeToken(lvt);
        return NULL;
    }
    TokenType dir=parser->current_token? parser->current_token->type : TOKEN_UNKNOWN; // Check NULL
    if(dir!=TOKEN_TO && dir!=TOKEN_DOWNTO){errorParser(parser,"Exp TO/DOWNTO"); if (lvt) freeToken(lvt); freeAST(lvn); freeAST(se); return NULL;} eat(parser,dir);
    AST* ee=expression(parser); // <<< Use expression() for end
    if(!ee || ee->type == AST_NOOP){errorParser(parser,"Exp end expr"); if (lvt) freeToken(lvt); freeAST(lvn); freeAST(se); return NULL;}
    if(!parser->current_token||parser->current_token->type!=TOKEN_DO){errorParser(parser,"Exp DO"); if (lvt) freeToken(lvt); freeAST(lvn); freeAST(se); freeAST(ee); return NULL;} eat(parser,TOKEN_DO);
    AST* bd=controlledStatement(parser); if(!bd || bd->type == AST_NOOP){errorParser(parser,"Exp body"); if (lvt) freeToken(lvt); freeAST(lvn); freeAST(se); freeAST(ee); return NULL;}
    ASTNodeType ft=(dir==TOKEN_TO)?AST_FOR_TO:AST_FOR_DOWNTO; AST* n=newASTNode(ft,NULL);
    setLeft(n,se); setRight(n,ee); setExtra(n,bd); addChild(n,lvn); // Loop var is child[0]
    if (lvt) freeToken(lvt);

    if (!declares_inline_var) {
        return n;
    }

    int decl_line = (se && se->token) ? se->token->line : (lvn->token ? lvn->token->line : 0);
    AST *decl_name = newASTNode(AST_VARIABLE, lvn->token);
    AST *decl_type = inferInlineForVarType(se, decl_line);
    if (!decl_name || !decl_type) {
        freeAST(decl_name);
        freeAST(decl_type);
        freeAST(n);
        return NULL;
    }

    AST *decl = newASTNode(AST_VAR_DECL, NULL);
    addChild(decl, decl_name);
    setRight(decl, decl_type);
    decl->var_type = decl_type->var_type;
    setTypeAST(lvn, decl_type->var_type);
    if (lvn->type_def) {
        freeAST(lvn->type_def);
        lvn->type_def = NULL;
    }
    lvn->type_def = copyAST(decl_type);
    addChild(n, decl);
    return n;
}

AST *writelnStatement(Parser *parser) {
    // Allow calling writeln as identifier for compatibility if needed, otherwise use keyword
    if(parser->current_token && parser->current_token->type==TOKEN_IDENTIFIER && strcasecmp(parser->current_token->value,"writeln")==0)eat(parser,TOKEN_IDENTIFIER);
    else eat(parser,TOKEN_WRITELN);
    AST* args=parseWriteArguments(parser); // Calls parseWriteArgument -> expression
    AST* n=newASTNode(AST_WRITELN,NULL);
    if(args){ // Transfer children safely
        n->children=args->children; n->child_count=args->child_count; n->child_capacity=args->child_capacity;
        args->children=NULL; args->child_count=0; args->child_capacity=0;
        for(int i=0;i<n->child_count;i++)if(n->children[i])n->children[i]->parent=n;
        free(args); // Free the compound wrapper struct
    } else { n->children=NULL;n->child_count=0; n->child_capacity=0; }
    return n;
}

AST *writeStatement(Parser *parser) {
    if(parser->current_token && parser->current_token->type==TOKEN_IDENTIFIER && strcasecmp(parser->current_token->value,"write")==0)eat(parser,TOKEN_IDENTIFIER);
    else eat(parser,TOKEN_WRITE);
    AST* args=parseWriteArguments(parser); // Calls parseWriteArgument -> expression
    AST* n=newASTNode(AST_WRITE,NULL);
    if(args){ // Transfer children safely
        n->children=args->children; n->child_count=args->child_count; n->child_capacity=args->child_capacity;
        args->children=NULL; args->child_count=0; args->child_capacity=0;
        for(int i=0;i<n->child_count;i++)if(n->children[i])n->children[i]->parent=n;
        free(args);
    } else { n->children=NULL;n->child_count=0; n->child_capacity=0; }
    return n;
}

AST *readStatement(Parser *parser) {
    if(parser->current_token && parser->current_token->type==TOKEN_IDENTIFIER && strcasecmp(parser->current_token->value,"read")==0)eat(parser,TOKEN_IDENTIFIER);
    else eat(parser,TOKEN_READ);
    AST* n=newASTNode(AST_READ,NULL); AST* args=NULL;
    if(parser->current_token && parser->current_token->type==TOKEN_LPAREN){
        eat(parser,TOKEN_LPAREN);
        args=exprList(parser); // <<< exprList calls expression
        if(!args || args->type==AST_NOOP){errorParser(parser,"Bad read args"); return n;}
        if(!parser->current_token || parser->current_token->type!=TOKEN_RPAREN){errorParser(parser,"Exp )"); return n;} eat(parser,TOKEN_RPAREN);
    } else {args=newASTNode(AST_COMPOUND,NULL); args->child_count=0; args->child_capacity=0;} // No args if no parens
    if(args){ // Transfer children
        n->children=args->children; n->child_count=args->child_count; n->child_capacity=args->child_capacity;
        args->children=NULL; args->child_count=0; args->child_capacity=0;
        for(int i=0;i<n->child_count;i++)if(n->children[i])n->children[i]->parent=n;
        free(args);
    } else {n->children=NULL;n->child_count=0; n->child_capacity=0;}
    return n;
}

AST *readlnStatement(Parser *parser) {
    if(parser->current_token && parser->current_token->type==TOKEN_IDENTIFIER && strcasecmp(parser->current_token->value,"readln")==0)eat(parser,TOKEN_IDENTIFIER);
    else eat(parser,TOKEN_READLN);
    AST* n=newASTNode(AST_READLN,NULL); AST* args=NULL;
    if(parser->current_token && parser->current_token->type==TOKEN_LPAREN){ // Optional parens
        eat(parser,TOKEN_LPAREN);
        if(parser->current_token && parser->current_token->type!=TOKEN_RPAREN) args=exprList(parser); // <<< exprList calls expression
        else {args=newASTNode(AST_COMPOUND,NULL); args->child_count=0; args->child_capacity=0;} // Empty list inside ()
        if(!args || args->type==AST_NOOP){errorParser(parser,"Bad readln args"); return n;} // Error check
        if(!parser->current_token || parser->current_token->type!=TOKEN_RPAREN){errorParser(parser,"Exp )"); return n;} eat(parser,TOKEN_RPAREN);
    } else {args=newASTNode(AST_COMPOUND,NULL); args->child_count=0; args->child_capacity=0;} // No args if no parens
    if(args){ // Transfer children
        n->children=args->children; n->child_count=args->child_count; n->child_capacity=args->child_capacity;
        args->children=NULL; args->child_count=0; args->child_capacity=0;
        for(int i=0;i<n->child_count;i++)if(n->children[i])n->children[i]->parent=n;
        free(args);
    } else {n->children=NULL;n->child_count=0; n->child_capacity=0;}
    return n;
}

AST *spawnStatement(Parser *parser) {
    eat(parser, TOKEN_SPAWN);
    AST *call = NULL;

    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token && parser->current_token->type == TOKEN_PROCEDURE) {
            call = parseAnonymousSpawnProcedure(parser);
        } else if (tokenIsIdentifierLike(parser->current_token)) {
            call = procedureCall(parser);
        } else {
            errorParser(parser, "Expected procedure identifier or anonymous procedure after SPAWN(");
            return newASTNode(AST_NOOP, NULL);
        }

        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
            errorParser(parser, "Expected ')' after SPAWN operand");
            freeAST(call);
            return newASTNode(AST_NOOP, NULL);
        }
        eat(parser, TOKEN_RPAREN);
    } else {
        if (!tokenIsIdentifierLike(parser->current_token)) {
            errorParser(parser, "Expected procedure identifier after SPAWN");
            return newASTNode(AST_NOOP, NULL);
        }
        call = procedureCall(parser);
    }

    AST *node = newThreadSpawn(call);
    setTypeAST(node, TYPE_INTEGER);
    return node;
}

AST *joinStatement(Parser *parser) {
    eat(parser, TOKEN_JOIN);
    AST *exprNode = expression(parser);
    if (!exprNode) return newASTNode(AST_NOOP, NULL);
    AST *node = newThreadJoin(exprNode);
    return node;
}

static AST *parseAnonymousSpawnProcedure(Parser *parser) {
    static PSCAL_THREAD_LOCAL unsigned anonymous_spawn_counter = 1;

    if (!parser || !parser->current_token || parser->current_token->type != TOKEN_PROCEDURE) {
        errorParser(parser, "Expected PROCEDURE for anonymous spawn routine");
        return NULL;
    }

    if (!parser->current_routine) {
        errorParser(parser, "Anonymous spawn procedures are only supported inside routines");
        return NULL;
    }

    AST *declarationsNode = parserCurrentRoutineDeclarations(parser);
    if (!declarationsNode) {
        errorParser(parser, "Internal error: current routine missing declaration list for anonymous spawn procedure");
        return NULL;
    }

    int line = parser->current_token->line;
    int column = parser->current_token->column;
    eat(parser, TOKEN_PROCEDURE);

    char generatedName[64];
    snprintf(generatedName, sizeof(generatedName), "__spawn_anon_%u", anonymous_spawn_counter++);
    Token *nameToken = newToken(TOKEN_IDENTIFIER, generatedName, line, column);
    if (!nameToken) {
        pascalParseStop();
    }

    AST *node = newASTNode(AST_PROCEDURE_DECL, nameToken);
    freeToken(nameToken);
    if (!node) {
        pascalParseStop();
    }
    setTypeAST(node, TYPE_VOID);

    HashTable *outer_table = current_procedure_table;
    HashTable *my_table = pushProcedureTable();
    AST *saved_routine = parser->current_routine;
    // The literal sits in the enclosing routine's body, where that routine's
    // declaration section is no longer an open scope: open it again, so its
    // variables (a local named `pos`, say) hide built-ins of the same name
    // inside the literal as they do outside it.
    int literal_scope_at = parser->open_scope_count++;
    if (literal_scope_at < (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) {
        parser->open_scopes[literal_scope_at].routine = saved_routine;
        parser->open_scopes[literal_scope_at].decls = declarationsNode;
    }
    parser->current_routine = node;
    enterRoutine(parser);
    int outer_constants = compilerConstantsEnterRoutine();

    AST *local_declarations = declarations(parser, false);
    AST *blockNode = newASTNode(AST_BLOCK, NULL);
    addChild(blockNode, local_declarations);
    blockNode->is_global_scope = false;
    setRight(node, blockNode);
    AST *compound_body = compoundStatement(parser);
    addChild(blockNode, compound_body);

    compilerConstantsLeaveRoutine(outer_constants);
    leaveRoutine(parser);
    parser->current_routine = saved_routine;
    parser->open_scope_count--;
    node->symbol_table = (Symbol*)my_table;
    popProcedureTable(false);

    addChild(declarationsNode, node);
    addProcedure(parser, node, parser->current_unit_name_context, outer_table);

    AST *call = newASTNode(AST_PROCEDURE_CALL, node->token);
    return call;
}

static AST *parseAnonymousRoutineLiteral(Parser *parser) {
    static PSCAL_THREAD_LOCAL unsigned anonymous_routine_counter = 1;

    if (!parser || !parser->current_token ||
        (parser->current_token->type != TOKEN_FUNCTION &&
         parser->current_token->type != TOKEN_PROCEDURE)) {
        errorParser(parser, "Expected FUNCTION or PROCEDURE for anonymous routine literal");
        return NULL;
    }

    if (!parser->current_routine) {
        errorParser(parser, "Anonymous routine literals are only supported inside routines");
        return NULL;
    }

    AST *declarationsNode = parserCurrentRoutineDeclarations(parser);
    if (!declarationsNode) {
        errorParser(parser, "Internal error: current routine missing declaration list for anonymous routine literal");
        return NULL;
    }

    bool isFunction = parser->current_token->type == TOKEN_FUNCTION;
    int line = parser->current_token->line;
    int column = parser->current_token->column;
    eat(parser, parser->current_token->type);

    char generatedName[64];
    snprintf(generatedName, sizeof(generatedName), "__anon_%u", anonymous_routine_counter++);
    Token *nameToken = newToken(TOKEN_IDENTIFIER, generatedName, line, column);
    if (!nameToken) {
        pascalParseStop();
    }

    AST *node = newASTNode(isFunction ? AST_FUNCTION_DECL : AST_PROCEDURE_DECL, nameToken);
    freeToken(nameToken);
    if (!node) {
        pascalParseStop();
    }
    setTypeAST(node, isFunction ? TYPE_UNKNOWN : TYPE_VOID);

    enterRoutine(parser);
    AST *params = NULL;
    if (parser->current_token && parser->current_token->type == TOKEN_LPAREN) {
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
            params = paramList(parser);
        }
        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
            errorParser(parser, "Expected ')' to close anonymous routine parameter list");
            if (params) freeAST(params);
            freeAST(node);
            return NULL;
        }
        eat(parser, TOKEN_RPAREN);
    }

    if (params) {
        adoptRoutineParameters(node, params);
    }

    if (isFunction) {
        if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
            errorParser(parser, "Expected ':' and return type for anonymous function literal");
            freeAST(node);
            return NULL;
        }
        eat(parser, TOKEN_COLON);

        AST *returnType = typeSpecifier(parser, 0);
        if (!returnType || returnType->type == AST_NOOP) {
            errorParser(parser, "Invalid return type for anonymous function literal");
            if (returnType) freeAST(returnType);
            freeAST(node);
            return NULL;
        }
        setRight(node, returnType);
        node->var_type = returnType->var_type;
    }

    // The ';' after the header is optional: Delphi writes none
    // (`procedure begin ... end`, `function(x: Integer): Integer var t: ...`),
    // as PSCAL's own spawn(procedure begin ... end) does.
    if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
        eat(parser, TOKEN_SEMICOLON);
    } else if (!parser->current_token ||
               (parser->current_token->type != TOKEN_BEGIN &&
                parser->current_token->type != TOKEN_VAR &&
                parser->current_token->type != TOKEN_CONST &&
                parser->current_token->type != TOKEN_TYPE &&
                parser->current_token->type != TOKEN_LABEL)) {
        errorParser(parser, "Expected ';', a declaration or BEGIN after anonymous routine literal header");
        freeAST(node);
        return NULL;
    }

    HashTable *outer_table = current_procedure_table;
    HashTable *my_table = pushProcedureTable();
    AST *saved_routine = parser->current_routine;
    // The literal sits in the enclosing routine's body, where that routine's
    // declaration section is no longer an open scope: open it again, so its
    // variables (a local named `pos`, say) hide built-ins of the same name
    // inside the literal as they do outside it.
    int literal_scope_at = parser->open_scope_count++;
    if (literal_scope_at < (int)(sizeof(parser->open_scopes) / sizeof(parser->open_scopes[0]))) {
        parser->open_scopes[literal_scope_at].routine = saved_routine;
        parser->open_scopes[literal_scope_at].decls = declarationsNode;
    }
    parser->current_routine = node;
    int outer_constants = compilerConstantsEnterRoutine();

    AST *local_declarations = declarations(parser, false);
    AST *blockNode = newASTNode(AST_BLOCK, NULL);
    addChild(blockNode, local_declarations);
    blockNode->is_global_scope = false;
    if (isFunction) {
        setExtra(node, blockNode);
    } else {
        setRight(node, blockNode);
    }
    AST *compound_body = compoundStatement(parser);
    addChild(blockNode, compound_body);

    compilerConstantsLeaveRoutine(outer_constants);
    leaveRoutine(parser);
    parser->current_routine = saved_routine;
    parser->open_scope_count--;
    node->symbol_table = (Symbol*)my_table;
    popProcedureTable(false);

    addChild(declarationsNode, node);
    addProcedure(parser, node, parser->current_unit_name_context, outer_table);

    AST *literalType = newASTNode(AST_PROC_PTR_TYPE, node->token);
    setTypeAST(literalType, TYPE_POINTER);
    if (node->child_count > 0) {
        AST *paramListCopy = newASTNode(AST_LIST, NULL);
        for (int i = 0; i < node->child_count; i++) {
            AST *paramCopy = copyAST(node->children[i]);
            if (!paramCopy) {
                pascalParseStop();
            }
            addChild(paramListCopy, paramCopy);
        }
        addChild(literalType, paramListCopy);
    }
    if (isFunction && node->right) {
        setRight(literalType, copyAST(node->right));
    }

    AST *literalNode = newASTNode(AST_PROCEDURE_CALL, node->token);
    setTypeAST(literalNode, TYPE_POINTER);
    literalNode->type_def = literalType;
    return literalNode;
}
// exprList: Calls expression
AST *exprList(Parser *parser) {
    AST *node=newASTNode(AST_COMPOUND,NULL);
    AST *arg=expression(parser); // <<< Use expression()
    if(!arg||arg->type==AST_NOOP){errorParser(parser,"Expected expression in list"); freeAST(node); return NULL;} // Check result
    addChild(node,arg);
    while(parser->current_token && parser->current_token->type==TOKEN_COMMA){
        eat(parser,TOKEN_COMMA);
        arg=expression(parser); // <<< Use expression()
        if(!arg||arg->type==AST_NOOP){errorParser(parser,"Expected expression after comma"); return node;} // Return partial list
        addChild(node,arg);
    }
    return node;
}

// --- Modify parseSetConstructor function ---
AST *parseSetConstructor(Parser *parser) {
    if(!parser->current_token || parser->current_token->type != TOKEN_LBRACKET){errorParser(parser,"Exp ["); return NULL;} eat(parser, TOKEN_LBRACKET);
    AST *sn=newASTNode(AST_SET,NULL); setTypeAST(sn,TYPE_SET);
    if(parser->current_token && parser->current_token->type!=TOKEN_RBRACKET){
        while(1){
            AST* el=parseWriteArgument(parser);
            if(!el||el->type==AST_NOOP){errorParser(parser,"Bad set elem"); break;}
            // Runtime checks ordinal compatibility
            if(parser->current_token && parser->current_token->type==TOKEN_DOTDOT){
                eat(parser,TOKEN_DOTDOT); AST* re=expression(parser); // <<< Use expression()
                if(!re||re->type==AST_NOOP){errorParser(parser,"Bad range end"); freeAST(el); break;}
                // Runtime checks compatibility
                AST* rn=newASTNode(AST_SUBRANGE,NULL); setLeft(rn,el); setRight(rn,re); addChild(sn,rn);
            } else { addChild(sn,el); } // Single element
            if(parser->current_token && parser->current_token->type==TOKEN_COMMA)eat(parser,TOKEN_COMMA); else break;
        }
    }
    if(!parser->current_token || parser->current_token->type!=TOKEN_RBRACKET){errorParser(parser,"Exp ]"); return sn;} eat(parser,TOKEN_RBRACKET); return sn;
}

AST *enumDeclaration(Parser *parser) {
    Token *enumToken = parser->current_token; // Store the TYPE NAME token
    if (!tokenIsIdentifierLike(enumToken)) {
         errorParser(parser, "Expected type name for enum declaration");
         return newASTNode(AST_NOOP, NULL); // Error recovery
    }
    eat(parser, enumToken->type); // Consume type name

    eat(parser, TOKEN_EQUAL);
    eat(parser, TOKEN_LPAREN);

    // Node for the overall Enum Type (e.g., tmyenum)
    // *** FIX 1: Use the correct type name token (enumToken) ***
    AST *node = newASTNode(AST_ENUM_TYPE, enumToken);
    setTypeAST(node, TYPE_ENUM); // Mark the type node itself as ENUM type

    int ordinal = 0;
    char *typeNameStr = strdup(enumToken->value); // Store the type name string for symbol table

    // Parse enumeration values (e.g., valone, valtwo, ...)
    while (currentTokenIsIdentifierLike(parser)) {
        Token *valueToken = parser->current_token; // Token for the VALUE (e.g., valone)
        eat(parser, valueToken->type);

        // Create the AST node for this specific enum VALUE
        AST *valueNode = newASTNode(AST_ENUM_VALUE, valueToken);
        valueNode->i_val = ordinal++; // Set its ordinal value

        // *** FIX 2: Ensure var_type is set for ENUM_VALUE node ***
        setTypeAST(valueNode, TYPE_ENUM); // Mark value node as ENUM type

        // Add valueNode directly as child of 'node' (AST_ENUM_TYPE)
        addChild(node, valueNode);

        // --- Symbol Table Handling (Cleaned up version) ---
        // Insert the symbol for the enum VALUE (e.g., "valone")
        // Pass the parent TYPE node ('node') as the type definition hint.
        insertGlobalSymbol(valueToken->value, TYPE_ENUM, node);
        Symbol *symCheck = lookupGlobalSymbol(valueToken->value);
        EnumObj *symCheck_enum_obj = symCheck && symCheck->value ? PSCAL_VALUE_PTR(*symCheck->value, EnumObj) : NULL;
        if (symCheck_enum_obj) {
            symCheck_enum_obj->ordinal = valueNode->i_val; // Ensure ordinal is correct
            /* Enum members are constants for global lookup and caching */
            symCheck->is_const = true;
            // enum_name should be set correctly by insertGlobalSymbol now
        }
        // --- End Symbol Table Handling ---

        if (parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
        } else {
            break;
        }
    }

    free(typeNameStr); // Free the duplicated type name string
    eat(parser, TOKEN_RPAREN);

    // Remove the incorrect setLeft call (already done in previous fix)

    node->i_val = pscalLexerPackEnum();   /* {$packenum N} in force here */
    insertType(enumToken->value, node); // Register the type name ("tmyenum") linked to the AST_ENUM_TYPE node
    return node; // Return the main AST_ENUM_TYPE node
}

// Parses an expression possibly followed by formatting specifiers.
// Syntax: <expression> [ : <fieldWidth> [ : <decimalPlaces> ] ]
AST *parseWriteArgument(Parser *parser) {
    int expr_line, expr_column;
    currentTokenPosition(parser, &expr_line, &expr_column);
    
    AST *exprNode = expression(parser); // <<< Use expression()
    if (!exprNode || exprNode->type == AST_NOOP) { errorParser(parser, "Expected expression in write argument"); return newASTNode(AST_NOOP, NULL); }

    if (parser->current_token && parser->current_token->type == TOKEN_COLON) {
        /* The width and the decimals are any integer expressions, as in Free
         * Pascal; a constant one is folded into FORMAT_VALUE. */
        eat(parser, TOKEN_COLON);
        AST *widthExpr = expression(parser);
        if (!widthExpr || widthExpr->type == AST_NOOP) {
            errorParser(parser, "Expected field width");
            if (widthExpr) freeAST(widthExpr);
            return exprNode;
        }
        AST *precExpr = NULL;
        if (parser->current_token && parser->current_token->type == TOKEN_COLON) {
            eat(parser, TOKEN_COLON);
            precExpr = expression(parser);
            if (!precExpr || precExpr->type == AST_NOOP) {
                errorParser(parser, "Expected decimal places");
                if (precExpr) freeAST(precExpr);
                precExpr = NULL;
            }
        }
        long long w = 0, p = -1;
        bool wConst = false, pConst = (precExpr == NULL);
        Value wv = evaluateCompileTimeValue(widthExpr);
        if (IS_INTLIKE(wv) && VALUE_TYPE(wv) != TYPE_BOOLEAN && VALUE_TYPE(wv) != TYPE_CHAR &&
            AS_INTEGER(wv) >= 0 && AS_INTEGER(wv) <= 65534) {
            w = AS_INTEGER(wv);
            wConst = true;
        }
        freeValue(&wv);
        if (precExpr) {
            Value pv = evaluateCompileTimeValue(precExpr);
            if (IS_INTLIKE(pv) && VALUE_TYPE(pv) != TYPE_BOOLEAN && VALUE_TYPE(pv) != TYPE_CHAR &&
                AS_INTEGER(pv) >= 0 && AS_INTEGER(pv) <= 65534) {
                p = AS_INTEGER(pv);
                pConst = true;
            }
            freeValue(&pv);
        }
        AST *fmt = newASTNode(AST_FORMATTED_EXPR, NULL);
        setLeft(fmt, exprNode);
        char fs[48];
        snprintf(fs, sizeof(fs), "%lld,%lld", wConst ? w : 0, pConst ? p : -1);
        fmt->token = newToken(TOKEN_STRING_CONST, fs, expr_line, expr_column); // "width,precision"
        if (wConst && pConst) {
            freeAST(widthExpr);
            if (precExpr) freeAST(precExpr);
        } else {
            addChild(fmt, widthExpr);
            if (precExpr) addChild(fmt, precExpr);
        }
        setTypeAST(fmt, TYPE_STRING);
        return fmt;
    } else {
        return exprNode; // No formatting
    }
}

/* WriteStr(S, args...): each argument after the first may carry
 * :width[:decimals], as Write's do. The '(' is already eaten. */
static AST *parseWriteStrArgumentList(Parser *parser) {
    AST *args = newASTNode(AST_COMPOUND, NULL);
    if (!args) return NULL;
    while (1) {
        AST *arg = parseWriteArgument(parser);
        if (!arg || arg->type == AST_NOOP) {
            errorParser(parser, "Expected expression for WriteStr argument");
            if (arg) freeAST(arg);
            break;
        }
        addChild(args, arg);
        if (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
            eat(parser, TOKEN_COMMA);
            continue;
        }
        break;
    }
    return args;
}

/* WriteStr(S, a, b:5, c:8:2) is S := a + b:5 + c:8:2, each argument made
 * into the text Write gives it (a formatted expression with no width is
 * that text). A program's own routine named WriteStr is left alone. */
static AST *pascalRewriteWriteStr(Parser *parser, AST *call) {
    (void)parser;
    if (!call || call->type != AST_PROCEDURE_CALL || call->left || !call->token ||
        !call->token->value || strcasecmp(call->token->value, "writestr") != 0 ||
        call->child_count < 1)
        return call;
    if (lookupProcedure("writestr")) return call;
    AST *target = call->children[0];
    if (!target || target->type == AST_FORMATTED_EXPR) {
        errorParser(parser, "WriteStr's first argument is the string variable to write to");
        return call;
    }
    if (call->child_count < 2) {
        errorParser(parser, "WriteStr needs something to write after its string variable");
        return call;
    }
    int line = call->token->line, column = call->token->column;
    AST *value = NULL;
    for (int i = 1; i < call->child_count; i++) {
        AST *arg = call->children[i];
        call->children[i] = NULL;
        if (!arg) continue;
        if (arg->type != AST_FORMATTED_EXPR) {
            AST *fmt = newASTNode(AST_FORMATTED_EXPR, NULL);
            setLeft(fmt, arg);
            fmt->token = newToken(TOKEN_STRING_CONST, "-1,-1", line, column); /* no width */
            setTypeAST(fmt, TYPE_STRING);
            arg = fmt;
        }
        if (!value) {
            value = arg;
        } else {
            Token *plus = newToken(TOKEN_PLUS, "+", line, column);
            AST *sum = newASTNode(AST_BINARY_OP, plus);
            freeToken(plus);
            setLeft(sum, value);
            setRight(sum, arg);
            setTypeAST(sum, TYPE_STRING);
            value = sum;
        }
    }
    call->children[0] = NULL;
    AST *assign = newASTNode(AST_ASSIGN, NULL);
    setLeft(assign, target);
    setRight(assign, value);
    freeAST(call);
    return assign;
}

// Parses the STR built-in argument list, allowing optional width/precision on the first argument.
static AST *parseStrArgumentList(Parser *parser) {
    AST *args = newASTNode(AST_COMPOUND, NULL);
    if (!args) { return NULL; }

    AST *first = parseWriteArgument(parser);
    if (!first || first->type == AST_NOOP) {
        errorParser(parser, "Expected expression for Str argument");
        freeAST(args);
        return NULL;
    }
    addChild(args, first);

    while (parser->current_token && parser->current_token->type == TOKEN_COMMA) {
        eat(parser, TOKEN_COMMA);
        AST *next = expression(parser);
        if (!next || next->type == AST_NOOP) {
            errorParser(parser, "Expected expression after comma in Str arguments");
            return args;
        }
        addChild(args, next);
    }

    return args;
}

AST *parseArrayInitializer(Parser *parser) {
    refuseDeepNesting(parser);
    if(!parser->current_token || parser->current_token->type!=TOKEN_LPAREN){errorParser(parser,"Exp ("); return NULL;} eat(parser, TOKEN_LPAREN);
    AST *n=newASTNode(AST_ARRAY_LITERAL,NULL); setTypeAST(n,TYPE_ARRAY);
    if(parser->current_token && parser->current_token->type!=TOKEN_RPAREN){
        while(1){
            /* ((1, 2), (3, 4)): an element that is itself a list is a
             * nested initializer (an array of arrays). */
            AST* el = (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
                       parenthesesHoldRow(parser))
                          ? parseArrayInitializer(parser)
                          : expression(parser);
            if(!el || el->type==AST_NOOP){errorParser(parser,"Bad array init expr"); break;} addChild(n,el);
            if(parser->current_token && parser->current_token->type==TOKEN_COMMA)eat(parser,TOKEN_COMMA); else break;
        }
    }
    if(!parser->current_token || parser->current_token->type!=TOKEN_RPAREN){errorParser(parser,"Exp )"); return n;} eat(parser,TOKEN_RPAREN); return n;
}

static AST *parseRecordConstructor(Parser *parser) {
    AST *recordLiteral = newASTNode(AST_RECORD_LITERAL, parser->current_token);
    bool sawField = false;

    while (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
        if (!currentTokenIsIdentifierLike(parser)) {
            errorParser(parser, "Expected field name in record constructor");
            freeAST(recordLiteral);
            return newASTNode(AST_NOOP, NULL);
        }

        TokenType fieldTokenType = parser->current_token->type;
        Token *fieldToken = copyToken(parser->current_token);
        usePlainName(fieldToken);
        AST *fieldName = newASTNode(AST_VARIABLE, fieldToken);
        if (fieldToken) {
            freeToken(fieldToken);
        }
        eat(parser, fieldTokenType);

        if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
            errorParser(parser, "Expected ':' after record constructor field name");
            freeAST(recordLiteral);
            return newASTNode(AST_NOOP, NULL);
        }
        eat(parser, TOKEN_COLON);

        /* An array field's value is a list, `Rows: (1, 2, 3)`. */
        AST *fieldValue = (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
                           !initializerIsRecordConstant(parser) && parenthesesHoldListOf(parser, false))
                              ? parseArrayInitializer(parser)
                              : expression(parser);
        if (!fieldValue || fieldValue->type == AST_NOOP) {
            errorParser(parser, "Expected expression after record constructor field name");
            freeAST(recordLiteral);
            return newASTNode(AST_NOOP, NULL);
        }

        AST *fieldAssign = newASTNode(AST_ASSIGN, NULL);
        setLeft(fieldAssign, fieldName);
        setRight(fieldAssign, fieldValue);
        addChild(recordLiteral, fieldAssign);
        sawField = true;

        if (parser->current_token && parser->current_token->type == TOKEN_SEMICOLON) {
            eat(parser, TOKEN_SEMICOLON);
            continue;
        }

        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
            errorParser(parser, "Expected ';' or ')' after record constructor field");
            freeAST(recordLiteral);
            return newASTNode(AST_NOOP, NULL);
        }
    }

    if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
        errorParser(parser, "Expected ')' after record constructor");
        freeAST(recordLiteral);
        return newASTNode(AST_NOOP, NULL);
    }
    eat(parser, TOKEN_RPAREN);

    if (!sawField) {
        errorParser(parser, "Record constructor must initialize at least one field");
        freeAST(recordLiteral);
        return newASTNode(AST_NOOP, NULL);
    }

    return recordLiteral;
}

Token *peekToken(Parser *parser) {
    // 1. Save the current lexer state
    Lexer backupLexerState = *(parser->lexer);

    // 2. Get the next token (this advances the internal lexer state)
    //    getNextToken allocates memory for the returned token.
    Token *peekedToken = getNextToken(parser->lexer);

    // 3. Restore the original lexer state
    *(parser->lexer) = backupLexerState;

    // 4. Return the peeked token.
    //    IMPORTANT: The caller is responsible for freeing this token later!
    return peekedToken;
}

AST *expression(Parser *parser) {
    refuseDeepNesting(parser);
    AST *node = simpleExpression(parser);
    // Check for NULL or NOOP returned from simpleExpression
    if (!node || node->type == AST_NOOP) {
        // Error should have been reported by simpleExpression or below
        // Return NOOP to signify failure at this level
        return newASTNode(AST_NOOP, NULL);
    }

    // Check for a relational operator
    while (parser->current_token && (
           parser->current_token->type == TOKEN_GREATER || parser->current_token->type == TOKEN_GREATER_EQUAL ||
           parser->current_token->type == TOKEN_EQUAL || parser->current_token->type == TOKEN_LESS ||
           parser->current_token->type == TOKEN_LESS_EQUAL || parser->current_token->type == TOKEN_NOT_EQUAL ||
           parser->current_token->type == TOKEN_IN))
    {
        Token *opOriginal = parser->current_token;
        Token *opCopied = copyToken(opOriginal); // Copy token before eating
        if(!opCopied) { /* Malloc error */ pascalParseStop(); } // Check copy result
        eat(parser, opOriginal->type); // Eat original token

        AST *right;
        // Parse the right-hand side using simpleExpression for ALL relational operators, including IN.
         right = simpleExpression(parser);
         if (!right || right->type == AST_NOOP) {
             // simpleExpression should report errors
             // errorParser(parser, "Failed to parse right operand for relational operator"); // Already reported
             freeToken(opCopied); if(node) freeAST(node); return newASTNode(AST_NOOP, NULL); // Cleanup
         }

        // Create binary operation node using the copied token
        AST *new_node = newASTNode(AST_BINARY_OP, opCopied);
        freeToken(opCopied); // Free the copied token now

        setLeft(new_node, node); // Link existing node as left child
        setRight(new_node, right); // Link new RHS as right child
        setTypeAST(new_node, TYPE_BOOLEAN); // Relational ops result in Boolean
        node = new_node; // Update main node pointer

        // Standard Pascal does not chain relational operators like a = b = c
        // If followed by AND/OR, that's handled at a different precedence level.
        break; // Exit loop after processing one relational operator
    }
    if (parser->current_token && parser->current_token->type == TOKEN_QUESTION) {
        Token *questionOriginal = parser->current_token;
        Token *questionCopy = copyToken(questionOriginal);
        if (!questionCopy) { pascalParseStop(); }
        eat(parser, TOKEN_QUESTION);

        AST *thenExpr = expression(parser);
        if (!thenExpr || thenExpr->type == AST_NOOP) {
            if (questionCopy) freeToken(questionCopy);
            if (thenExpr && thenExpr->type == AST_NOOP) freeAST(thenExpr);
            if (node) freeAST(node);
            return newASTNode(AST_NOOP, NULL);
        }

        if (!parser->current_token || parser->current_token->type != TOKEN_COLON) {
            errorParser(parser, "Expected ':' in ternary expression");
            if (questionCopy) freeToken(questionCopy);
            freeAST(thenExpr);
            if (node) freeAST(node);
            return newASTNode(AST_NOOP, NULL);
        }
        eat(parser, TOKEN_COLON);

        AST *elseExpr = expression(parser);
        if (!elseExpr || elseExpr->type == AST_NOOP) {
            if (questionCopy) freeToken(questionCopy);
            if (elseExpr && elseExpr->type == AST_NOOP) freeAST(elseExpr);
            freeAST(thenExpr);
            if (node) freeAST(node);
            return newASTNode(AST_NOOP, NULL);
        }

        AST *ternaryNode = newASTNode(AST_TERNARY, questionCopy);
        if (questionCopy) freeToken(questionCopy);
        setLeft(ternaryNode, node);
        setRight(ternaryNode, thenExpr);
        setExtra(ternaryNode, elseExpr);
        setTypeAST(ternaryNode, TYPE_UNKNOWN);
        node = ternaryNode;
    }
    return node;
}

// simpleExpression: Parses terms combined with additive operators (+, -, OR, XOR).
// simpleExpression ::= [ sign ] term { additive_op term }
AST *simpleExpression(Parser *parser) {
    AST *node = NULL;
    /* A leading sign belongs to the first factor, as in Free Pascal: -x and 255
     * is (-x) and 255, and -1 shr 1 shifts -1. factor() parses the sign. (ISO
     * Pascal applies it to the whole term; the two differ only for and, shl
     * and shr.) */
    node = pascalTerm(parser);
    if (!node || node->type == AST_NOOP) {
        return newASTNode(AST_NOOP, NULL); // term reported the error
    }

    // Loop for additive operators (+, -, OR, XOR)
    while (parser->current_token && (
           parser->current_token->type == TOKEN_PLUS || parser->current_token->type == TOKEN_MINUS ||
           parser->current_token->type == TOKEN_OR || parser->current_token->type == TOKEN_XOR ))
    {
        Token *opOriginal = parser->current_token;
        Token *opCopied = copyToken(opOriginal); // Copy token before eating
        if (!opCopied) { pascalParseStop(); }
        eat(parser, opOriginal->type); // Eat original op token

        AST *right = pascalTerm(parser); // Parse the next term
        if (!right || right->type == AST_NOOP) {
            // term should have reported error
            // errorParser(parser, "Expected term after additive operator"); // Already reported
            freeToken(opCopied); return node; // Return partially built tree on error
        }

        // Create binary op node using copied token
        AST *new_node = newASTNode(AST_BINARY_OP, opCopied);
        freeToken(opCopied); // Free copied token

        setLeft(new_node, node); // Link previous tree as left
        setRight(new_node, right); // Link new term as right
        // Infer type (eval will do final checks)
        setTypeAST(new_node, inferBinaryOpType(node->var_type, right->var_type));
        node = new_node; // Update main node pointer
    }
    return node;
}

// term: Parses factors combined with multiplicative operators (*, /, DIV, MOD, AND, SHL, SHR).
// term ::= factor { multiplicative_op factor }
AST *pascalTerm(Parser *parser) {
    AST *node = factor(parser);
    if (!node || node->type == AST_NOOP) {
       // factor should have reported error
       return newASTNode(AST_NOOP, NULL); // Propagate error
    }

    // Loop for multiplicative operators
    while (parser->current_token && (
           parser->current_token->type == TOKEN_MUL || parser->current_token->type == TOKEN_SLASH ||
           parser->current_token->type == TOKEN_INT_DIV || parser->current_token->type == TOKEN_MOD ||
           parser->current_token->type == TOKEN_AND || parser->current_token->type == TOKEN_SHL ||
           parser->current_token->type == TOKEN_SHR))
    {
        Token *opOriginal = parser->current_token;
        Token *opCopied = copyToken(opOriginal); // Copy token before eating
        if (!opCopied) { pascalParseStop(); }
        eat(parser, opOriginal->type); // Eat original op token

        AST *right = factor(parser); // Parse the next factor
        if (!right || right->type == AST_NOOP) {
            // factor should have reported error
            // errorParser(parser, "Expected factor after multiplicative operator"); // Already reported
            freeToken(opCopied); return node; // Return partially built tree
        }

        // Create binary op node using copied token
        AST *new_node = newASTNode(AST_BINARY_OP, opCopied);
        freeToken(opCopied); // Free copied token

        setLeft(new_node, node); // Link previous tree as left
        setRight(new_node, right); // Link new factor as right
        // Infer type (eval will do final checks)
        setTypeAST(new_node, inferBinaryOpType(node->var_type, right->var_type));
        node = new_node; // Update main node pointer
    }
    return node;
}

// factor: Parses literals, variables, function calls, NOT, parenthesized expressions, set constructors, and '@' addr-of.
// factor ::= literal | variable | function_call | '(' expression ')' | NOT factor | '[' set_elements ']' | '@' IDENTIFIER
/* Turbo/Free Pascal control-character constants: `^I` is #9, `^[` is #27,
 * `^@` is #0.  Only where an operand starts (factor or a string-literal run),
 * so `p^` and the type `^T` keep their meaning.  The character must follow
 * the caret directly and a letter must stand alone (`^Ix` is not one).  When
 * the current token is such a caret, it becomes a char-code string token and
 * the lexer moves past the character. */
static void convertCaretControlChar(Parser *parser) {
    Token *tok = parser->current_token;
    Lexer *lx = parser->lexer;
    if (!tok || tok->type != TOKEN_CARET || !lx || lx->pos >= lx->text_len) {
        return;
    }
    unsigned char c = (unsigned char)lx->text[lx->pos];
    unsigned char upper = (unsigned char)toupper(c);
    if (upper < '@' || upper > '_') {
        return;
    }
    if (isalpha(c) || c == '_') {
        if (lx->pos + 1 < lx->text_len) {
            unsigned char after = (unsigned char)lx->text[lx->pos + 1];
            if (isalnum(after) || after == '_') {
                return;
            }
        }
    }
    unsigned char code = (unsigned char)(upper - '@');
    char encoded[2] = { (char)code, '\0' };
    Token *charTok = newToken(TOKEN_STRING_CONST, encoded, tok->line, tok->column);
    charTok->length = 1;
    charTok->is_char_code = true;
    charTok->char_code_value = code;
    advance(lx); /* the next eat() lexes from just after the character */
    freeToken(tok);
    parser->current_token = charTok;
}

/* When the current identifier is a function that can be called with no
 * arguments and a '.', '[' or '^' follows it, eats the identifier and
 * returns the call; NULL (nothing eaten) otherwise. */
static AST *parserParameterlessCallBeforeSelector(Parser *parser) {
    Token *ident = parser ? parser->current_token : NULL;
    if (!ident || ident->type != TOKEN_IDENTIFIER || !ident->value) return NULL;
    Token *next = peekToken(parser);
    bool selector = next && (next->type == TOKEN_PERIOD || next->type == TOKEN_LBRACKET ||
                             next->type == TOKEN_CARET);
    if (next) freeToken(next);
    if (!selector) return NULL;
    if (parser->current_routine && parser->current_routine->token &&
        parser->current_routine->token->value &&
        strcasecmp(parser->current_routine->token->value, ident->value) == 0) {
        return NULL;
    }
    AST probe;
    memset(&probe, 0, sizeof(probe));
    probe.type = AST_VARIABLE;
    probe.token = ident;
    if (parserIdentifierResolvesToValue(parser, &probe) || lookupType(ident->value)) return NULL;
    Symbol *procSym = lookupProcedure(ident->value);
    if (!procSym && parser->current_unit_name_context) {
        char qualified[512];
        snprintf(qualified, sizeof(qualified), "%s.%s", parser->current_unit_name_context, ident->value);
        procSym = lookupProcedure(qualified);
    }
    if (procSym && procSym->is_alias && procSym->real_symbol) procSym = procSym->real_symbol;
    if (!procSym || !procSym->type_def || procSym->type_def->type != AST_FUNCTION_DECL) return NULL;
    AST *call = newASTNode(AST_PROCEDURE_CALL, ident);
    eat(parser, TOKEN_IDENTIFIER);
    pascalApplyDefaultArguments(parser, call);
    if (procSym->type_def->right) setTypeAST(call, procSym->type_def->right->var_type);
    else setTypeAST(call, procSym->type);
    return call;
}

AST *factor(Parser *parser) {
    refuseDeepNesting(parser);
    convertCaretControlChar(parser);
    // *** Use initial token type and pointer like in typeSpecifier ***
    Token *initialToken = parser->current_token;
    TokenType initialTokenType = initialToken ? initialToken->type : TOKEN_UNKNOWN;
    AST *node = NULL;

    /* CodePointer(x) is Pointer(x): System's CodePointer is a Pointer. */
    if (initialTokenType == TOKEN_IDENTIFIER && initialToken->value &&
        strcasecmp(initialToken->value, "codepointer") == 0 && !lookupType(initialToken->value)) {
        Token *lookahead = peekToken(parser);
        bool call = lookahead && lookahead->type == TOKEN_LPAREN;
        if (lookahead) freeToken(lookahead);
        if (call) {
            initialToken->type = TOKEN_POINTER;
            initialTokenType = TOKEN_POINTER;
        }
    }

    if (initialTokenType == TOKEN_UNKNOWN) {
        errorParser(parser, "Unexpected end of input in factor");
        return newASTNode(AST_NOOP, NULL);
    }

    #ifdef DEBUG
    // Optional: Add logging if needed
    // if (dumpExec) fprintf(stderr, "[DEBUG_FACTOR] Entry: Token %s ('%s')\n", tokenTypeToString(initialTokenType), initialToken->value ? initialToken->value : "NULL");
    #endif

    /* Addr(x) is @x and BitSizeOf(x) is 8 * SizeOf(x) (Free Pascal's
     * System; a bitpacked member's own bits), unless the program declares
     * a routine of that name. */
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value && strcasecmp(initialToken->value, "string") == 0) {
        /* SizeOf(string): which of the two it is depends on {$H} here. */
        Token *next = peekToken(parser);
        if (next && next->type == TOKEN_RPAREN) {
            free(initialToken->value);
            initialToken->value = strdup(parser->lexer && parser->lexer->long_strings ? "ansistring" : "shortstring");
            initialToken->length = strlen(initialToken->value);
        }
        if (next) freeToken(next);
    }
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value &&
        strcasecmp(initialToken->value, "default") == 0 && !lookupProcedure(initialToken->value)) {
        /* Default(T): the value a variable of type T starts with. */
        Token *next = peekToken(parser);
        bool call = next && next->type == TOKEN_LPAREN;
        if (next) freeToken(next);
        if (call) {
            node = newASTNode(AST_PROCEDURE_CALL, initialToken);
            eat(parser, initialTokenType);
            eat(parser, TOKEN_LPAREN);
            setRight(node, typeSpecifier(parser, 0));
            node->type_def = node->right;
            setTypeAST(node, node->right ? node->right->var_type : TYPE_VOID);
            eat(parser, TOKEN_RPAREN);
            return node;
        }
    }
    if (tokenTypeIsIdentifierLike(initialTokenType) && initialToken->value &&
        (strcasecmp(initialToken->value, "addr") == 0 || strcasecmp(initialToken->value, "bitsizeof") == 0) &&
        !lookupProcedure(initialToken->value)) {
        Token *next = peekToken(parser);
        bool call = next && next->type == TOKEN_LPAREN;
        if (next) freeToken(next);
        if (call) {
            bool isAddr = strcasecmp(initialToken->value, "addr") == 0;
            Token *nameTok = copyToken(initialToken);
            eat(parser, initialTokenType);
            eat(parser, TOKEN_LPAREN);
            AST *arg = isAddr ? lvalue(parser) : expression(parser);
            if (!arg || arg->type == AST_NOOP || !parser->current_token ||
                parser->current_token->type != TOKEN_RPAREN) {
                errorParser(parser, "Expected ) after the argument");
                if (nameTok) freeToken(nameTok);
                if (arg) freeAST(arg);
                return newASTNode(AST_NOOP, NULL);
            }
            eat(parser, TOKEN_RPAREN);
            if (isAddr) {
                Token *atTok = newToken(TOKEN_AT, "@", nameTok ? nameTok->line : 0, 0);
                node = newASTNode(AST_ADDR_OF, atTok);
                freeToken(atTok);
                setLeft(node, arg);
            } else {
                Token *sizeTok = newToken(TOKEN_IDENTIFIER, "sizeof", nameTok ? nameTok->line : 0, 0);
                AST *sizeCall = newASTNode(AST_PROCEDURE_CALL, sizeTok);
                freeToken(sizeTok);
                addChild(sizeCall, arg);
                Token *mulTok = newToken(TOKEN_MUL, "*", nameTok ? nameTok->line : 0, 0);
                node = newASTNode(AST_BINARY_OP, mulTok);
                freeToken(mulTok);
                Token *eightTok = newToken(TOKEN_INTEGER_CONST, "8", nameTok ? nameTok->line : 0, 0);
                AST *eight = newASTNode(AST_NUMBER, eightTok);
                freeToken(eightTok);
                setTypeAST(eight, TYPE_INTEGER);
                setLeft(node, eight);
                setRight(node, sizeCall);
                /* Marks BitSizeOf: of a bitpacked record's field or array's
                 * element it is that member's bits (compiler.c). */
                node->i_val = 1;
            }
            if (nameTok) freeToken(nameTok);
            return node;
        }
    }

    if (initialTokenType == TOKEN_SPAWN) {
        node = spawnStatement(parser);
        return node;
    } else if (initialTokenType == TOKEN_NIL) {
        Token* c = copyToken(initialToken); // Copy the initial NIL token
        eat(parser, TOKEN_NIL);             // Consume NIL, frees original initialToken
        node = newASTNode(AST_NIL, c);      // Create node with the copy
        freeToken(c);                       // Free the copy
        // Set the AST node's type to TYPE_NIL, aligning with the Value representation.
        setTypeAST(node, TYPE_NIL);
        return node; // <<< RETURN IMMEDIATELY
    } else if (initialTokenType == TOKEN_TRUE || initialTokenType == TOKEN_FALSE) {
        Token* c = copyToken(initialToken);
        if (!c && initialToken) { /* Malloc error */ pascalParseStop(); } // Check copyToken result
        eat(parser, initialTokenType);
        node = newASTNode(AST_BOOLEAN, c);
        if (!node && c) { /* Malloc error */ freeToken(c); pascalParseStop(); } // Check newASTNode result
        
        // newASTNode might have made its own copy of c for node->token,
        // so c itself can be freed after newASTNode uses it.
        if (c) freeToken(c);

        setTypeAST(node, TYPE_BOOLEAN);
        
        // >>> ADD THIS LINE BACK <<<
        node->i_val = (initialTokenType == TOKEN_TRUE) ? 1 : 0;
        if (parser->current_token && parser->current_token->type == TOKEN_PERIOD) {
            return parsePostfixHelperTail(parser, node);   /* True.ToString */
        }

        #ifdef DEBUG
        if(dumpExec && node && node->token) { // Added NULL checks for node and node->token
            fprintf(stderr, "PARSER factor() AST_BOOLEAN: token=%s, node->i_val SET TO %d\n",
                    pscalPlainName(node->token->value), node->i_val);
        } else if (dumpExec && node) {
             fprintf(stderr, "PARSER factor() AST_BOOLEAN: token=NULL_TOKEN_IN_NODE, node->i_val SET TO %d\n", node->i_val);
        }
        #endif
        return node;

    } else if (initialTokenType == TOKEN_NOT) {
        Token* c = copyToken(initialToken);
        eat(parser, TOKEN_NOT); // Eat NOT
        node = newASTNode(AST_UNARY_OP, c); freeToken(c);
        // Recursively call factor - this will get the *next* token correctly
        AST* op = factor(parser);
        if(!op || op->type == AST_NOOP){ errorParser(parser,"Exp operand after NOT"); freeAST(node); return newASTNode(AST_NOOP, NULL);}
        setLeft(node, op);
        setTypeAST(node, TYPE_BOOLEAN);
        return node; // <<< RETURN IMMEDIATELY

    } else if (initialTokenType == TOKEN_PLUS || initialTokenType == TOKEN_MINUS) {
        Token* c = copyToken(initialToken);
        eat(parser, initialTokenType); // Eat unary +/-
        node = newASTNode(AST_UNARY_OP, c); freeToken(c);
        // Recursively call factor
        AST* op = factor(parser);
        if(!op || op->type == AST_NOOP){ errorParser(parser,"Exp operand after unary +/-"); freeAST(node); return newASTNode(AST_NOOP, NULL);}
        setLeft(node, op);
        // Type depends on operand, set during annotation or eval
        setTypeAST(node, op->var_type); // Tentative type
        return node; // <<< RETURN IMMEDIATELY

    } else if (initialTokenType == TOKEN_INTEGER_CONST || initialTokenType == TOKEN_HEX_CONST || initialTokenType == TOKEN_REAL_CONST) {
        Token* c = copyToken(initialToken);
        eat(parser, initialTokenType); // Eat the number token
        node = newASTNode(AST_NUMBER, c); freeToken(c);
        VarType literalType = TYPE_INTEGER;
        if (initialTokenType == TOKEN_REAL_CONST) {
            /* Free Pascal types a real literal by its value: one a Single holds
             * exactly (1.0, 0.5, 1e10) is a Single, any other (0.1) a Double. */
            double v = node->token && node->token->value ? strtod(node->token->value, NULL) : 0.0;
            float fv = (float)v;
            literalType = (isfinite(v) && isfinite(fv) && (double)fv == v &&
                           !(parser->lexer && parser->lexer->min_fp_const_double))
                              ? TYPE_FLOAT : TYPE_REAL;
        }
        setTypeAST(node, literalType);
        if (parser->current_token && parser->current_token->type == TOKEN_PERIOD) {
            return parsePostfixHelperTail(parser, node);   /* 12.ToString */
        }
        return node; // <<< RETURN IMMEDIATELY

    } else if (initialTokenType == TOKEN_STRING_CONST) {
        /* Concatenate immediately adjacent string tokens (including `#nn` char codes)
         * into a single literal.  The lexer represents `#0` with `length == 0`, so
         * treat those as single-byte segments while copying. */
        size_t bufferLen = 0;
        size_t bufferCap = 0;
        char *buffer = NULL;
        bool allCharCodes = true;
        int initialLine = initialToken ? initialToken->line : 0;
        int initialColumn = initialToken ? initialToken->column : 0;
        /* initialToken is freed by the first eat() below; capture everything now. */
        uint32_t initialCharCode = initialToken ? initialToken->char_code_value : 0;

        while (parser->current_token && parser->current_token->type == TOKEN_STRING_CONST) {
            Token *segment = parser->current_token;
            size_t chunkLen = segment->length;
            if (segment->is_char_code && chunkLen == 0) {
                chunkLen = 1;
            }

            size_t required = bufferLen + chunkLen + 1; // keep space for terminator
            if (required > bufferCap) {
                size_t newCap = bufferCap ? bufferCap : 16;
                while (newCap < required) {
                    if (newCap > SIZE_MAX / 2) {
                        newCap = required;
                        break;
                    }
                    newCap *= 2;
                }
                char *resized = realloc(buffer, newCap);
                if (!resized) {
                    free(buffer);
                    fprintf(stderr, "Memory allocation error concatenating string literal\n");
                    pascalParseStop();
                }
                buffer = resized;
                bufferCap = newCap;
            }

            if (chunkLen > 0 && segment->value) {
                memcpy(buffer + bufferLen, segment->value, chunkLen);
                bufferLen += chunkLen;
            }

            if (!segment->is_char_code && chunkLen > 0) {
                allCharCodes = false;
            }

            eat(parser, TOKEN_STRING_CONST);
            convertCaretControlChar(parser); /* 'line'^M^J */
        }

        if (!buffer) {
            bufferCap = 1;
            buffer = malloc(bufferCap);
            if (!buffer) {
                fprintf(stderr, "Memory allocation error concatenating empty string literal\n");
                pascalParseStop();
            }
        }

        buffer[bufferLen] = '\0';

        /* A PSCAL string cannot hold #0 (its text ends there): 'a'#0'b' was
         * silently 'a'. A lone #0 is a Char and is fine. */
        if (bufferLen > 1 && memchr(buffer, 0, bufferLen)) {
            errorParser(parser, "a string cannot contain #0 in PSCAL (the text would end there); "
                                "use an array of Char or a byte array for data with zero bytes");
        }

        Token combinedToken = {0};
        combinedToken.type = TOKEN_STRING_CONST;
        combinedToken.value = buffer;
        combinedToken.length = bufferLen;
        combinedToken.line = initialLine;
        combinedToken.column = initialColumn;
        combinedToken.is_char_code = (bufferLen == 1) && allCharCodes;
        combinedToken.char_code_value = combinedToken.is_char_code ? initialCharCode : 0;

        node = newASTNode(AST_STRING, &combinedToken);

        VarType literalType = TYPE_STRING;
        if (bufferLen == 1) {
            literalType = TYPE_CHAR;
        } else if (combinedToken.value) {
            uint32_t codepoint = 0;
            size_t advance = 0;
            if (decodeUtf8Codepoint(combinedToken.value, bufferLen, &codepoint, &advance) &&
                advance == bufferLen) {
                literalType = TYPE_WIDECHAR;
            } else if (isValidUtf8Bytes(combinedToken.value, bufferLen) &&
                       utf8CodepointCount(combinedToken.value, bufferLen) < bufferLen) {
                literalType = TYPE_UNICODE_STRING;
            }
        }
        free(buffer);
        setTypeAST(node, literalType);
        /* 'ab'.PadRight(5), '0123456789ABCDEF'[n]: a helper method on a literal of two or
         * more characters, or one of them (a one-character literal is a Char, which has none). */
        TokenType next = parser->current_token && bufferLen != 1 ? parser->current_token->type : TOKEN_EOF;
        if (next == TOKEN_LBRACKET) return parsePostfixHelperTail(parser, node);
        if (next != TOKEN_PERIOD) return node;

    } else if (initialTokenType == TOKEN_IDENTIFIER) {
        /* F.Field, F[i], F^ with F a function that takes no arguments: the
         * selector applies to F's result, as in Free Pascal (PeekToken.Kind).
         * A variable, parameter or constant of that name, or F's own name
         * inside F, keeps its usual meaning. */
        AST *selectedCall = parserParameterlessCallBeforeSelector(parser);
        if (selectedCall) {
            node = parsePostfixSelectors(parser, selectedCall);
            return node;
        }
        // IDENTIFIER case: call lvalue, which handles ., [], ^ and eats tokens internally
        node = lvalue(parser); // lvalue consumes the identifier and potential subsequent tokens
        if (!node || node->type == AST_NOOP) return newASTNode(AST_NOOP, NULL);
        // Check if it's a function call (lvalue doesn't handle the LPAREN).
        // Expression parsing previously only accepted plain identifiers here,
        // which rejected qualified calls like Unit.Func(...) or Obj.Method(...).
        if (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
            (node->type == AST_VARIABLE || node->type == AST_FIELD_ACCESS)) {
             if (node->type == AST_VARIABLE) {
                 // Plain identifier call: replace the temporary variable node
                 // with a procedure-call node that owns the copied token.
                 AST* funcCallNode = newASTNode(AST_PROCEDURE_CALL, node->token);
                 freeAST(node); // Free the original AST_VARIABLE node.
                 node = funcCallNode; // The new procedure call node is now our main node.
             } else {
                 // Qualified call: preserve the selector/receiver carried in the
                 // AST_FIELD_ACCESS node and just retag it as a call node.
                 node->type = AST_PROCEDURE_CALL;
             }

             eat(parser, TOKEN_LPAREN);      // Eat '('
             bool isStrCall = (node->token && node->token->value && strcasecmp(node->token->value, "str") == 0);
             if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                 AST* args = isStrCall ? parseStrArgumentList(parser) : exprList(parser); // Parse argument list
                 if (!args || args->type == AST_NOOP) { errorParser(parser,"Bad arg list"); return node; }
                 // Transfer arguments safely
                 if (args && args->type == AST_COMPOUND && args->child_count > 0) {
                      node->children = args->children; node->child_count = args->child_count; node->child_capacity = args->child_capacity; astTakeDepth(node, args);
                      args->children = NULL; args->child_count = 0; args->child_capacity = 0;
                      for(int i=0; i < node->child_count; i++) if(node->children[i]) node->children[i]->parent = node;
                  } else { node->children = NULL; node->child_count = 0; node->child_capacity=0; }
                  if(args) freeAST(args); // Free compound wrapper
             } else { node->children = NULL; node->child_count = 0; node->child_capacity=0; } // Empty arg list '()'
             if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) { errorParser(parser,"Expected ) after args"); return node;}
             eat(parser, TOKEN_RPAREN); // Eat ')'
             pascalApplyDefaultArguments(parser, node);

             // Type annotation will set the function's return type later
        }
        /* Ops[i](a, b), P^(x): a call through an element or a dereference
         * that holds a routine. The call has no name; its callee is left. */
        else if (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
                 (node->type == AST_ARRAY_ACCESS || node->type == AST_DEREFERENCE)) {
            AST* callNode = newASTNode(AST_PROCEDURE_CALL, NULL);
            setLeft(callNode, node);
            node = callNode;
            eat(parser, TOKEN_LPAREN);
            if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                AST* args = exprList(parser);
                if (!args || args->type == AST_NOOP) { errorParser(parser, "Bad arg list"); return node; }
                if (args->type == AST_COMPOUND) {
                    for (int i = 0; i < args->child_count; i++) {
                        if (args->children[i]) { args->children[i]->parent = NULL; addChild(node, args->children[i]); }
                        args->children[i] = NULL;
                    }
                    args->child_count = 0;
                }
                freeAST(args);
            }
            if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) { errorParser(parser, "Expected ) after args"); return node; }
            eat(parser, TOKEN_RPAREN);
        }
        // Check if lvalue returned a simple variable that might be a parameter-less function
        else if (node->type == AST_VARIABLE) {
                // <<<< MODIFICATION START >>>>
                // Check for built-in functions FIRST, as they are a special case.
                /* Pred, Succ, Lo, Hi and the like always take an argument, so
                 * the bare name is a program's own variable (a list's `pred`
                 * and `succ` links, a range's `lo` and `hi`), never a call. */
                static const char *const kNeedsArgument[] = {
                    "pred", "succ", "lo", "hi", "frac", "hexstr", "binstr", "concat", NULL
                };
                bool needsArgument = false;
                for (int k = 0; node->token && node->token->value && kNeedsArgument[k]; k++) {
                    if (strcasecmp(node->token->value, kNeedsArgument[k]) == 0) needsArgument = true;
                }
                if (node->token && !needsArgument &&
                    isBuiltin(node->token->value) &&
                    getBuiltinType(node->token->value) == BUILTIN_TYPE_FUNCTION &&
                    !parserIdentifierResolvesToValue(parser, node)) {
                    
                    #ifdef DEBUG
                    fprintf(stderr, "[DEBUG factor] IDENTIFIER '%s' is a built-in FUNCTION. Converting to AST_PROCEDURE_CALL.\n", node->token->value);
                    #endif

                    node->type = AST_PROCEDURE_CALL;
                    node->bare_name = true;
                    node->children = NULL;
                    node->child_count = 0;
                    node->child_capacity = 0;
                    // Set return type from our known built-in return types.
                    // This avoids relying on the dummy AST from the procedure_table.
                    setTypeAST(node, getBuiltinReturnType(node->token->value));
                
                } else {
                    // If not a built-in, check the user-defined procedure table.
                    bool shadowed = parserValueShadowsFunction(parser, node);
                    Symbol *procSym = (node->token && !shadowed) ? lookupProcedure(node->token->value) : NULL;
                    if (!procSym && !shadowed && node->token && parser->current_unit_name_context) {
                        /* Inside a unit its own routines are entered as unit.name. */
                        char qualified[512];
                        snprintf(qualified, sizeof(qualified), "%s.%s",
                                 parser->current_unit_name_context, node->token->value);
                        procSym = lookupProcedure(qualified);
                    }
                    if (procSym && procSym->is_alias && procSym->real_symbol) {
                        procSym = procSym->real_symbol;
                    }

                    if (procSym && procSym->type_def && procSym->type_def->type == AST_FUNCTION_DECL) {
                        
                        #ifdef DEBUG
                        fprintf(stderr, "[DEBUG factor] IDENTIFIER '%s' is a user-defined FUNCTION. Converting to AST_PROCEDURE_CALL.\n", node->token->value);
                        #endif

                        node->type = AST_PROCEDURE_CALL; // Change type to parameter-less call
                        node->bare_name = true;
                        node->children = NULL;
                        node->child_count = 0;
                        node->child_capacity = 0;
                        pascalApplyDefaultArguments(parser, node);
                        
                        if (procSym->type_def->right) {
                            setTypeAST(node, procSym->type_def->right->var_type);
                        } else {
                            setTypeAST(node, procSym->type);
                        }

                    } else if (procSym) { // It's a procedure (not a function) used as a value
                        // Treat bare procedure identifiers in expression context as their address.
                        // This allows CreateThread(Worker) as a convenience for @Worker.
                        AST* addrNode = newASTNode(AST_ADDR_OF, NULL);
                        addrNode->bare_name = true;
                        setLeft(addrNode, node); // Transfer ownership of variable node as child
                        setTypeAST(addrNode, TYPE_POINTER);
                        node = addrNode;
                    }
                    // Otherwise, it's just a variable/constant reference.
                }
                // <<<< MODIFICATION END >>>>
            }
        /* Curry(9)(8)(7), MakeCounter()(): calling the procedure value a
         * call returns, as `Ops[i](a, b)` calls an element: a nameless call
         * whose callee is left. */
        while (node && node->type == AST_PROCEDURE_CALL && parser->current_token &&
               parser->current_token->type == TOKEN_LPAREN) {
            AST* callNode = newASTNode(AST_PROCEDURE_CALL, NULL);
            setLeft(callNode, node);
            node = callNode;
            eat(parser, TOKEN_LPAREN);
            if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
                AST* args = exprList(parser);
                if (!args || args->type == AST_NOOP) { errorParser(parser, "Bad arg list"); return node; }
                if (args->type == AST_COMPOUND) {
                    for (int i = 0; i < args->child_count; i++) {
                        if (args->children[i]) { args->children[i]->parent = NULL; addChild(node, args->children[i]); }
                        args->children[i] = NULL;
                    }
                    args->child_count = 0;
                }
                freeAST(args);
            }
            if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) { errorParser(parser, "Expected ) after args"); return node; }
            eat(parser, TOKEN_RPAREN);
        }
        // If lvalue returned DEREFERENCE, FIELD_ACCESS, ARRAY_ACCESS, it's used as is.
        // No immediate return needed here as lvalue consumed the relevant tokens.
        // Flow continues to end.

    } else if (initialTokenType == TOKEN_AT) {
        // Address-of operator: @Identifier, @Array[Index], etc.
        Token* atTok = copyToken(initialToken);
        eat(parser, TOKEN_AT);

        AST* target = NULL;
        if (currentTokenIsIdentifierLike(parser)) {
            target = lvalue(parser);
        } else {
            errorParser(parser, "Expected addressable expression after '@'");
            if (atTok) freeToken(atTok);
            return newASTNode(AST_NOOP, NULL);
        }

        if (!target || target->type == AST_NOOP) {
            if (atTok) freeToken(atTok);
            return target ? target : newASTNode(AST_NOOP, NULL);
        }

        AST* addrNode = newASTNode(AST_ADDR_OF, atTok);
        if (atTok) freeToken(atTok);
        setLeft(addrNode, target);
        // Type will be annotated later (typically TYPE_POINTER)
        return addrNode;

    } else if (initialTokenType == TOKEN_LPAREN) {
        eat(parser, TOKEN_LPAREN); // Eat '('
        bool isRecordConstructor = false;
        if (currentTokenIsIdentifierLike(parser)) {
            Token *lookahead = peekToken(parser);
            isRecordConstructor = (lookahead && lookahead->type == TOKEN_COLON);
            if (lookahead) {
                freeToken(lookahead);
            }
        }

        if (isRecordConstructor) {
            node = parseRecordConstructor(parser);
            if (!node || node->type == AST_NOOP) {
                return newASTNode(AST_NOOP, NULL);
            }
        } else {
            node = expression(parser); // Parse sub-expression
            if (!node || node->type == AST_NOOP) { return newASTNode(AST_NOOP, NULL); }
            if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) {
                errorParser(parser,"Expected )");
                freeAST(node);
                return newASTNode(AST_NOOP, NULL);
            }
            eat(parser, TOKEN_RPAREN); // Eat ')'
        }
        // Flow continues to end, return node

    } else if (initialTokenType == TOKEN_LBRACKET) {
        // Parse set constructor '[ ... ]'
        node = parseSetConstructor(parser); // Consumes tokens internally
        if (!node || node->type == AST_NOOP) { return newASTNode(AST_NOOP, NULL); }
        setTypeAST(node, TYPE_SET);
        // Flow continues to end, return node

    } else if (initialTokenType == TOKEN_FUNCTION || initialTokenType == TOKEN_PROCEDURE) {
        node = parseAnonymousRoutineLiteral(parser);
        if (!node || node->type == AST_NOOP) {
            return newASTNode(AST_NOOP, NULL);
        }

    } else if (initialTokenType == TOKEN_POINTER) {
        /* Pointer(x), a cast: of a pointer, or of an integer to carry. */
        Token *name = newToken(TOKEN_IDENTIFIER, "__pas_to_pointer", initialToken->line, initialToken->column);
        Token *ptrWord = copyToken(initialToken);
        eat(parser, TOKEN_POINTER);
        if (!parser->current_token || parser->current_token->type != TOKEN_LPAREN) {
            /* the type's name itself: SizeOf(Pointer) */
            freeToken(name);
            free(ptrWord->value);
            ptrWord->value = strdup("pointer");
            ptrWord->length = 7;
            ptrWord->type = TOKEN_IDENTIFIER;
            AST *typeName = newASTNode(AST_VARIABLE, ptrWord);
            freeToken(ptrWord);
            setTypeAST(typeName, TYPE_POINTER);
            return typeName;
        }
        freeToken(ptrWord);
        eat(parser, TOKEN_LPAREN);
        AST *inner = expression(parser);
        if (!inner || inner->type == AST_NOOP || !parser->current_token ||
            parser->current_token->type != TOKEN_RPAREN) {
            freeToken(name);
            if (inner && inner->type != AST_NOOP) errorParser(parser, "Expected ) after Pointer(");
            freeAST(inner);
            return newASTNode(AST_NOOP, NULL);
        }
        eat(parser, TOKEN_RPAREN);
        node = newASTNode(AST_PROCEDURE_CALL, name);
        freeToken(name);
        addChild(node, inner);
        setTypeAST(node, TYPE_POINTER);

    } else {
        errorParser(parser, "Unexpected token in factor");
        return newASTNode(AST_NOOP, NULL);
    }

    // If node is still NULL after all checks, something went wrong internally
    if (!node) {
        errorParser(parser, "Internal error: factor resulted in NULL node");
        return newASTNode(AST_NOOP, NULL);
    }

    node = parsePostfixSelectors(parser, node);
    if (!node || node->type == AST_NOOP) {
        return newASTNode(AST_NOOP, NULL);
    }
    /* IntToStr(n).PadLeft(6), s.PadLeft(5).Trim, (a + b).ToString: a method
     * call on a value, Free Pascal's type helpers. The call's left is the
     * receiver, as for a record's method. */
    while (parser->current_token && parser->current_token->type == TOKEN_LPAREN &&
           node->type == AST_FIELD_ACCESS && node->left) {
        node->type = AST_PROCEDURE_CALL;
        eat(parser, TOKEN_LPAREN);
        if (parser->current_token && parser->current_token->type != TOKEN_RPAREN) {
            AST* args = exprList(parser);
            if (!args || args->type == AST_NOOP) { errorParser(parser, "Bad arg list"); return node; }
            if (args->type == AST_COMPOUND) {
                for (int i = 0; i < args->child_count; i++) {
                    if (args->children[i]) { args->children[i]->parent = NULL; addChild(node, args->children[i]); }
                    args->children[i] = NULL;
                }
                args->child_count = 0;
            }
            freeAST(args);
        }
        if (!parser->current_token || parser->current_token->type != TOKEN_RPAREN) { errorParser(parser, "Expected ) after args"); return node; }
        eat(parser, TOKEN_RPAREN);
        node = parsePostfixSelectors(parser, node);
        if (!node || node->type == AST_NOOP) {
            return newASTNode(AST_NOOP, NULL);
        }
    }

    while (parser->current_token &&
           (parser->current_token->type == TOKEN_AS || parser->current_token->type == TOKEN_IS)) {
        TokenType opType = parser->current_token->type;
        Token *opCopy = copyToken(parser->current_token);
        if (!opCopy) {
            pascalParseStop();
        }
        eat(parser, opType);

        AST *targetType = parseTypeAssertionTarget(parser, opType);
        if (!targetType || targetType->type == AST_NOOP) {
            if (opCopy) freeToken(opCopy);
            if (targetType) freeAST(targetType);
            freeAST(node);
            return newASTNode(AST_NOOP, NULL);
        }

        AST *assertNode = newASTNode(AST_TYPE_ASSERT, opCopy);
        if (opCopy) freeToken(opCopy);
        setLeft(assertNode, node);
        setRight(assertNode, targetType);

        if (opType == TOKEN_IS) {
            setTypeAST(assertNode, TYPE_BOOLEAN);
        } else {
            AST *resolvedTarget = targetType->type_def ? targetType->type_def : targetType->right;
            if (!resolvedTarget) {
                resolvedTarget = targetType;
            }
            if (resolvedTarget) {
                setTypeAST(assertNode, resolvedTarget->var_type);
            } else {
                setTypeAST(assertNode, targetType->var_type);
            }
            assertNode->type_def = resolvedTarget;
        }
        node = assertNode;
    }

#ifdef DEBUG
if (dumpExec && node && node->token) { // Ensure node and node->token are not NULL
    fprintf(stderr, "[DEBUG_FACTOR_EXIT] Returning from factor(): initialTokenType=%s, node->type=%s, node->token->value='%s', node->token->type=%s\n",
            tokenTypeToString(initialTokenType),
            astTypeToString(node->type),
            node->token->value ? node->token->value : "NULL_VAL",
            tokenTypeToString(node->token->type));
    fflush(stderr);
} else if (dumpExec && node) {
    fprintf(stderr, "[DEBUG_FACTOR_EXIT] Returning from factor(): initialTokenType=%s, node->type=%s, node->token=NULL\n",
            tokenTypeToString(initialTokenType),
            astTypeToString(node->type));
    fflush(stderr);
} else if (dumpExec) {
    fprintf(stderr, "[DEBUG_FACTOR_EXIT] Returning from factor(): initialTokenType=%s, node is NULL\n",
            tokenTypeToString(initialTokenType));
    fflush(stderr);
}
#endif

    return node; // Return the created node
}

// --- Function to specifically parse ^TypeName ---
AST *parsePointerType(Parser *parser) {
    eat(parser, TOKEN_CARET); // Consume '^'

    // The next token *must* be a type identifier
    if (!tokenIsIdentifierLike(parser->current_token)) {
        errorParser(parser, "Expected type identifier after '^'");
        return NULL; // Indicate error
    }

    announceType(parser, parser->current_token);

    // --- Create a temporary node representing the base type identifier ---
    // This is needed to look up the type definition later during annotation.
    // We use AST_VARIABLE temporarily, but it signifies a type name here.
    // Alternatively, could use AST_TYPE_REFERENCE directly if preferred. Let's use VARIABLE for now.
    AST *baseTypeNameNode = newASTNode(AST_VARIABLE, parser->current_token); // Uses copy of token
    if (!baseTypeNameNode) { /* Malloc error */ pascalParseStop(); }
    // Set its var_type based on lookup or built-in check (optional here, annotation will do it)
    VarType baseVt = TYPE_VOID; // Placeholder
    if (strcasecmp(baseTypeNameNode->token->value, "integer") == 0) baseVt = TYPE_INTEGER;
    else if (strcasecmp(baseTypeNameNode->token->value, "real") == 0) baseVt = TYPE_REAL;
    // ... add other built-ins ...
    else {
        AST* lookedUpType = lookupType(baseTypeNameNode->token->value);
        if (lookedUpType) baseVt = lookedUpType->var_type;
    }
    if (baseVt == TYPE_VOID && strcasecmp(baseTypeNameNode->token->value, "string") == 0) {
        baseVt = TYPE_STRING;
        if (parser->lexer && !parser->lexer->long_strings) giveShortStringLength(baseTypeNameNode);
    }
    setTypeAST(baseTypeNameNode, baseVt); // Set tentative base type

    eat(parser, parser->current_token->type); // Consume the base type identifier

    // --- Create the AST_POINTER_TYPE node ---
    AST *pointerTypeNode = newASTNode(AST_POINTER_TYPE, NULL); // No specific token for the pointer type itself
    if (!pointerTypeNode) { freeAST(baseTypeNameNode); pascalParseStop(); }

    // Set the base type node as the 'right' child (consistent with array/record having base type in right)
    setRight(pointerTypeNode, baseTypeNameNode);

    // Set the overall type of this node to TYPE_POINTER
    setTypeAST(pointerTypeNode, TYPE_POINTER);

    return pointerTypeNode;
}
static AST *parseTypeAssertionTarget(Parser *parser, TokenType keywordToken) {
    if (!parser || !parser->current_token || !tokenIsIdentifierLike(parser->current_token)) {
        const char *kw = (keywordToken == TOKEN_IS) ? "'is'" : "'as'";
        char message[128];
        snprintf(message, sizeof(message), "Expected type name after %s", kw);
        errorParser(parser, message);
        return newASTNode(AST_NOOP, NULL);
    }

    Token *typeTokenCopy = copyToken(parser->current_token);
    if (!typeTokenCopy) {
        pascalParseStop();
    }

    const char *typeNameSource = parser->current_token->value;
    char *typeNameCopy = NULL;
    if (typeNameSource) {
        typeNameCopy = strdup(typeNameSource);
        if (!typeNameCopy) {
            if (typeTokenCopy) freeToken(typeTokenCopy);
            pascalParseStop();
        }
    }
    TokenType typeToken = parser->current_token->type;
    eat(parser, typeToken);

    if (typeNameCopy) {
        toLowerString(typeNameCopy);
    }
    AST *resolvedType = typeNameCopy ? lookupType(typeNameCopy) : NULL;
    if (!resolvedType) {
        char message[160];
        snprintf(message, sizeof(message), "Unknown type '%s' in type assertion", pscalPlainName(typeNameCopy ? typeNameCopy : "<anonymous>"));
        errorParser(parser, message);
        if (typeTokenCopy) freeToken(typeTokenCopy);
        if (typeNameCopy) free(typeNameCopy);
        return newASTNode(AST_NOOP, NULL);
    }

    AST *typeRef = newASTNode(AST_TYPE_REFERENCE, typeTokenCopy);
    if (typeTokenCopy) freeToken(typeTokenCopy);
    setTypeAST(typeRef, resolvedType->var_type);
    typeRef->right = resolvedType;
    typeRef->type_def = resolvedType;
    if (typeNameCopy) free(typeNameCopy);
    return typeRef;
}
