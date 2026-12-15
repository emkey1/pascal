#include "Pascal/opt.h"
#include "core/types.h"
#include "core/utils.h"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <limits.h>

static int isConst(AST* n, double* out, int* is_float) {
    if (!n) return 0;
    if (n->type == AST_NUMBER && n->token) {
        if (n->var_type == TYPE_REAL || n->var_type == TYPE_FLOAT || n->token->type == TOKEN_REAL_CONST) {
            if (out) *out = strtod(n->token->value, NULL);
            /* 2: a Single (see the parser's literal typing), 1: a Double. */
            if (is_float) *is_float = (n->var_type == TYPE_FLOAT) ? 2 : 1;
        } else {
            long long v;
            if (n->token->type == TOKEN_HEX_CONST)
                v = strtoll(n->token->value, NULL, 16);
            else
                v = strtoll(n->token->value, NULL, 10);
            if (out) *out = (double)v;
            if (is_float) *is_float = 0;
        }
        return 1;
    } else if (n->type == AST_BOOLEAN) {
        if (out) *out = (double)(n->i_val != 0);
        if (is_float) *is_float = 0;
        return 1;
    }
    return 0;
}

static AST* foldBinary(AST* node) {
    double lv, rv; int lf, rf;
    if (!isConst(node->left, &lv, &lf) || !isConst(node->right, &rv, &rf))
        return node;
    int result_is_single = (lf == 2 || rf == 2) && lf != 1 && rf != 1;
    if (((lf && !rf) || (!lf && rf)) && !result_is_single)
        return node; // Avoid folding mixed int/real expressions (Single with an integer folds)
    double res = 0;
    int result_is_float = lf || rf;
    /* Free Pascal: Single with Single or an integer is computed in Single,
     * anything with a Double in Double, integer / integer in Double. */
    int result_is_bool = 0;
    switch (node->token->type) {
        case TOKEN_PLUS: res = result_is_single ? (double)((float)lv + (float)rv) : lv + rv; break;
        case TOKEN_MINUS: res = result_is_single ? (double)((float)lv - (float)rv) : lv - rv; break;
        case TOKEN_MUL: res = result_is_single ? (double)((float)lv * (float)rv) : lv * rv; break;
        case TOKEN_SLASH:
            if (rv == 0.0) return node;   /* left for the compiler's error */
            res = result_is_single ? (double)((float)lv / (float)rv) : lv / rv;
            result_is_float = 1;
            break;
        case TOKEN_INT_DIV:
            if (lf || rf) return node;
            res = (double)((long long)lv / (long long)rv);
            result_is_float = 0;
            break;
        case TOKEN_MOD:
            if (lf || rf) return node;
            res = (double)((long long)lv % (long long)rv);
            result_is_float = 0;
            break;
        case TOKEN_EQUAL: res = (lv == rv); result_is_bool = 1; break;
        case TOKEN_NOT_EQUAL: res = (lv != rv); result_is_bool = 1; break;
        case TOKEN_LESS: res = (lv < rv); result_is_bool = 1; break;
        case TOKEN_LESS_EQUAL: res = (lv <= rv); result_is_bool = 1; break;
        case TOKEN_GREATER: res = (lv > rv); result_is_bool = 1; break;
        case TOKEN_GREATER_EQUAL: res = (lv >= rv); result_is_bool = 1; break;
        case TOKEN_AND:
        case TOKEN_OR: {
            int left_is_bool = node->left &&
                (node->left->type == AST_BOOLEAN || node->left->var_type == TYPE_BOOLEAN);
            int right_is_bool = node->right &&
                (node->right->type == AST_BOOLEAN || node->right->var_type == TYPE_BOOLEAN);
            int is_and = node->token->type == TOKEN_AND;
            if (left_is_bool && right_is_bool) {
                res = is_and ? ((lv != 0) && (rv != 0)) : ((lv != 0) || (rv != 0));
                result_is_bool = 1;
            } else if (!left_is_bool && !right_is_bool && !lf && !rf) {
                /* 5 and 3 is 1, 6 or 1 is 7: bitwise on integers. */
                long long li = (long long)lv, ri = (long long)rv;
                res = (double)(is_and ? (li & ri) : (li | ri));
                result_is_float = 0;
            } else {
                return node;
            }
            break;
        }
        case TOKEN_XOR: {
            if (lf || rf) return node; // No folding for real operands
            int left_is_bool = node->left &&
                (node->left->type == AST_BOOLEAN || node->left->var_type == TYPE_BOOLEAN);
            int right_is_bool = node->right &&
                (node->right->type == AST_BOOLEAN || node->right->var_type == TYPE_BOOLEAN);
            if (left_is_bool && right_is_bool) {
                res = ((lv != 0) != (rv != 0));
                result_is_bool = 1;
            } else if (!left_is_bool && !right_is_bool) {
                long long li = (long long)lv;
                long long ri = (long long)rv;
                res = (double)(li ^ ri);
                result_is_float = 0;
            } else {
                return node; // Mixed boolean/integer types; leave for runtime
            }
            break;
        }
        default: return node;
    }

    int line = node->token ? node->token->line : 0;
    int col = node->token ? node->token->column : 0;
    Token *t;
    AST *newNode;
    if (result_is_bool) {
        t = newToken(res ? TOKEN_TRUE : TOKEN_FALSE, res ? "true" : "false", line, col);
        newNode = newASTNode(AST_BOOLEAN, t);
        freeToken(t);
        setTypeAST(newNode, TYPE_BOOLEAN);
        newNode->i_val = (res != 0) ? 1 : 0;
    } else if (result_is_float) {
        char buf[64];
        snprintf(buf, sizeof(buf), "%.17g", (double)res); /* round-trips a double */
        t = newToken(TOKEN_REAL_CONST, buf, line, col);
        newNode = newASTNode(AST_NUMBER, t);
        freeToken(t);
        setTypeAST(newNode, result_is_single ? TYPE_FLOAT : TYPE_REAL);
    } else {
        char buf[64];
        long long iv = (long long)res;
        snprintf(buf, sizeof(buf), "%lld", iv);
        t = newToken(TOKEN_INTEGER_CONST, buf, line, col);
        newNode = newASTNode(AST_NUMBER, t);
        freeToken(t);
        setTypeAST(newNode, TYPE_INTEGER);
        if (iv < INT_MIN || iv > INT_MAX) {
            freeAST(newNode);
            return node;
        }
        newNode->i_val = (int)iv;
    }
    freeAST(node);
    return newNode;
}

// `not` on an integer is bitwise, at the operand's own width (`not b` for a
// byte 5 is 250). Annotation types every `not` Boolean and the VM's NOT is
// logical, so `not 5` printed FALSE and `j := not i` stored 0. Rewrite it as
// an xor with the type's all-ones value; -1 covers the signed types and
// qword (an xor with a qword operand stays qword).
static AST* rewriteIntegerNot(AST* node) {
    if (!node || node->type != AST_UNARY_OP || !node->token || node->token->type != TOKEN_NOT || !node->left) {
        return node;
    }
    /* not UInt32(5), not Byte(5): Free Pascal folds an integer typecast of a
     * constant to a plain constant first, so the not is Int64's: -6. */
    AST* cast = node->left;
    if (cast->type == AST_PROCEDURE_CALL && !cast->left && cast->child_count == 1 && cast->token &&
        cast->token->value && isIntegerFamilyType(pascalCastTargetType(cast->token->value)) &&
        cast->children[0] && cast->children[0]->type == AST_NUMBER && cast->children[0]->token &&
        (cast->children[0]->token->type == TOKEN_INTEGER_CONST || cast->children[0]->token->type == TOKEN_HEX_CONST)) {
        const Token* lit = cast->children[0]->token;
        long long v = strtoll(lit->value, NULL, lit->type == TOKEN_HEX_CONST ? 16 : 10);
        char buf[32];
        bool qword = pascalCastTargetType(cast->token->value) == TYPE_UINT64;
        if (qword) snprintf(buf, sizeof(buf), "%llu", (unsigned long long)~v);
        else snprintf(buf, sizeof(buf), "%lld", ~v);
        Token* nt = newToken(TOKEN_INTEGER_CONST, buf, node->token->line, node->token->column);
        AST* n = newASTNode(AST_NUMBER, nt);
        freeToken(nt);
        n->i_val = ~v;
        /* The folded constant is an Int64 (a QWord for a QWord cast), so
         * (not QWord(0)) shl K and (not LongInt(0)) shl K shift 64 bits. */
        setTypeAST(n, qword ? TYPE_UINT64 : TYPE_INT64);
        freeAST(node);
        return n;
    }
    if (!isIntegerFamilyType(node->left->var_type)) {
        return node;
    }
    const char* mask = "-1";
    switch (node->left->var_type) {
        case TYPE_BYTE:
        case TYPE_UINT8:  mask = "255"; break;
        case TYPE_WORD:
        case TYPE_UINT16: mask = "65535"; break;
        case TYPE_UINT32: mask = "4294967295"; break;
        default: break;
    }
    int line = node->token->line;
    int col = node->token->column;
    Token* xt = newToken(TOKEN_XOR, "xor", line, col);
    AST* x = newASTNode(AST_BINARY_OP, xt);
    freeToken(xt);
    Token* mt = newToken(TOKEN_INTEGER_CONST, mask, line, col);
    AST* m = newASTNode(AST_NUMBER, mt);
    freeToken(mt);
    setTypeAST(m, strcmp(mask, "4294967295") == 0 ? TYPE_INT64 : TYPE_INTEGER);
    setLeft(x, node->left);
    node->left = NULL;
    setRight(x, m);
    setTypeAST(x, x->left->var_type);
    x->type_def = x->left->type_def;
    freeAST(node);
    return x;
}

static AST* foldUnary(AST* node) {
    double v; int vf;
    if (!isConst(node->left, &v, &vf)) return node;
    double res = v;
    int is_float = vf;
    int is_bool = 0;
    switch (node->token->type) {
        case TOKEN_MINUS: res = -v; break;
        case TOKEN_PLUS: res = v; break;
        case TOKEN_NOT: res = !(v != 0); is_float = 0; is_bool = 1; break;
        default: return node;
    }

    int line = node->token ? node->token->line : 0;
    int col = node->token ? node->token->column : 0;
    Token *t;
    AST *newNode;
    if (is_bool) {
        t = newToken(res ? TOKEN_TRUE : TOKEN_FALSE, res ? "true" : "false", line, col);
        newNode = newASTNode(AST_BOOLEAN, t);
        freeToken(t);
        setTypeAST(newNode, TYPE_BOOLEAN);
        newNode->i_val = (res != 0) ? 1 : 0;
    } else if (is_float) {
        char buf[64];
        snprintf(buf, sizeof(buf), "%.17g", (double)res); /* round-trips a double */
        t = newToken(TOKEN_REAL_CONST, buf, line, col);
        newNode = newASTNode(AST_NUMBER, t);
        freeToken(t);
        setTypeAST(newNode, vf == 2 ? TYPE_FLOAT : TYPE_REAL);
    } else {
        char buf[64];
        long long iv = (long long)res;
        snprintf(buf, sizeof(buf), "%lld", iv);
        t = newToken(TOKEN_INTEGER_CONST, buf, line, col);
        newNode = newASTNode(AST_NUMBER, t);
        freeToken(t);
        setTypeAST(newNode, TYPE_INTEGER);
        if (iv < INT_MIN || iv > INT_MAX) {
            freeAST(newNode);
            return node;
        }
        newNode->i_val = (int)iv;
    }
    freeAST(node);
    return newNode;
}

static AST* optimizeNode(AST* node) {
    if (!node) return NULL;
    setLeft(node, optimizeNode(node->left));
    setRight(node, optimizeNode(node->right));
    setExtra(node, optimizeNode(node->extra));
    int j = 0;
    for (int i = 0; i < node->child_count; ++i) {
        AST* child = optimizeNode(node->children[i]);
        if (child) {
            child->parent = node;
            node->children[j++] = child;
        }
    }
    node->child_count = j;

    switch (node->type) {
        case AST_BINARY_OP:
            /* `x and not m`: the not was typed Boolean when this and was
             * typed, and is an integer xor now (rewriteIntegerNot), so the
             * and is bitwise on integers, as ast.c types an and of two. */
            if (node->token && (node->token->type == TOKEN_AND || node->token->type == TOKEN_OR) &&
                node->var_type == TYPE_BOOLEAN && node->left && node->right &&
                isIntegerFamilyType(node->left->var_type) && isIntegerFamilyType(node->right->var_type)) {
                VarType lt = node->left->var_type, rt = node->right->var_type;
                bool wide = lt == TYPE_INT64 || rt == TYPE_INT64 || lt == TYPE_UINT64 || rt == TYPE_UINT64;
                setTypeAST(node, lt == rt ? lt : (wide ? TYPE_INT64 : TYPE_INTEGER));
            }
            return foldBinary(node);
        case AST_UNARY_OP: {
            AST* rewritten = rewriteIntegerNot(node);
            if (rewritten != node) return rewritten;
            return foldUnary(node);
        }
        case AST_IF: {
            double cond; int cf;
            if (isConst(node->left, &cond, &cf)) {
                AST* taken = (cond != 0) ? node->right : node->extra;
                AST* discard = (cond != 0) ? node->extra : node->right;
                /* A branch that can never run is still compiled, so the
                 * compiler checks it: `if false then nosuch(1)` must fail to
                 * compile like any other call to an undeclared routine, not
                 * vanish here. Only `if true then s` with no else, which
                 * discards nothing, is folded. */
                if (discard) break;
                freeAST(node->left);
                if (node->token) freeToken(node->token);
                free(node);
                return taken;
            }
            break;
        }
        case AST_TERNARY: {
            double cond; int cf;
            if (isConst(node->left, &cond, &cf)) {
                AST* taken = (cond != 0) ? node->right : node->extra;
                AST* discard = (cond != 0) ? node->extra : node->right;
                if (discard) break; /* compiled and checked, as for AST_IF */
                freeAST(node->left);
                if (node->token) freeToken(node->token);
                free(node);
                return taken;
            }
            break;
        }
        case AST_THREAD_SPAWN:
        case AST_THREAD_JOIN:
            break;
        default: break;
    }
    return node;
}

AST* optimizePascalAST(AST* node) {
    return optimizeNode(node);
}

