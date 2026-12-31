#include "Pascal/opt.h"
#include "compiler/compiler.h"
#include "core/types.h"
#include "core/utils.h"
#include "core/wide_int.h"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <limits.h>

static int isConst(AST* n, double* out, int* is_float) {
    if (!n) return 0;
    if (n->type == AST_NUMBER && n->token) {
        if (n->var_type == TYPE_LONG_DOUBLE) return 0; /* the typing pass has folded these */
        if (n->var_type == TYPE_REAL || n->var_type == TYPE_FLOAT || n->token->type == TOKEN_REAL_CONST) {
            if (out) *out = strtod(n->token->value, NULL);
            /* 2: a Single (see the parser's literal typing), 1: a Double. */
            if (is_float) *is_float = (n->var_type == TYPE_FLOAT) ? 2 : 1;
        } else {
            if (out) *out = asDbl(evaluateCompileTimeValue(n));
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

static AST* becomeNumber(AST* node, TokenType kind, const char* text, VarType type) {
    Token* t = newToken(kind, text, node->token->line, node->token->column);
    AST* number = newASTNode(AST_NUMBER, t);
    freeToken(t);
    setTypeAST(number, type);
    freeAST(node);
    return number;
}

static AST* becomeInteger(AST* node, Value value) {
    long long v = VAL_INT(value);
    char text[32];
    snprintf(text, sizeof(text), value.type == TYPE_UINT64 ? "%llu" : "%lld", v);
    AST* number = becomeNumber(node, TOKEN_INTEGER_CONST, text, TYPE_INTEGER); /* as the parser types them all */
    number->i_val = v < INT_MIN || v > INT_MAX ? 0 : (int)v;
    return number;
}

static AST* becomeReal(AST* node, double value, bool single) {
    char text[64];
    snprintf(text, sizeof(text), "%.17g", value); /* round-trips a double */
    return becomeNumber(node, TOKEN_REAL_CONST, text, single ? TYPE_FLOAT : TYPE_REAL);
}

static AST* becomeBoolean(AST* node, bool value) {
    Token* t = newToken(value ? TOKEN_TRUE : TOKEN_FALSE, value ? "true" : "false", node->token->line,
                        node->token->column);
    AST* folded = newASTNode(AST_BOOLEAN, t);
    freeToken(t);
    setTypeAST(folded, TYPE_BOOLEAN);
    folded->i_val = value;
    freeAST(node);
    return folded;
}

/* Two integer constants. Not through double, which has 53 bits: 9007199254740993 mod 10 was 2. What
 * does not fit is left to the VM, which knows about {$Q+}, and so is a division by zero, which a
 * program can catch. */
static AST* foldIntegers(AST* node) {
    Value left = evaluateCompileTimeValue(node->left), right = evaluateCompileTimeValue(node->right), result;
    if (!isIntegerFamilyType(left.type) || !isIntegerFamilyType(right.type)) return node;
    int order = wideIntCompare(wideIntOf(left), wideIntOf(right));
    bool overflows;
    switch (node->token->type) {
        case TOKEN_EQUAL: return becomeBoolean(node, order == 0);
        case TOKEN_NOT_EQUAL: return becomeBoolean(node, order != 0);
        case TOKEN_LESS: return becomeBoolean(node, order < 0);
        case TOKEN_LESS_EQUAL: return becomeBoolean(node, order <= 0);
        case TOKEN_GREATER: return becomeBoolean(node, order > 0);
        case TOKEN_GREATER_EQUAL: return becomeBoolean(node, order >= 0);
        case TOKEN_AND: result = pscalIntResultLike2(left, right, VAL_INT(left) & VAL_INT(right)); break;
        case TOKEN_OR: result = pscalIntResultLike2(left, right, VAL_INT(left) | VAL_INT(right)); break;
        case TOKEN_XOR: result = pscalIntResultLike2(left, right, VAL_INT(left) ^ VAL_INT(right)); break;
        default:
            if (!pscalFoldIntegers(node->token->type, left, right, &result, &overflows) || overflows) return node;
            break;
    }
    return becomeInteger(node, result);
}

static AST* foldBinary(AST* node) {
    double lv, rv; int lf, rf;
    if (!node->token || !isConst(node->left, &lv, &lf) || !isConst(node->right, &rv, &rf))
        return node;
    if (node->left->type == AST_NUMBER && node->right->type == AST_NUMBER && !lf && !rf &&
        node->token->type != TOKEN_SLASH)
        return foldIntegers(node);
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
        case TOKEN_EQUAL: res = (lv == rv); result_is_bool = 1; break;
        case TOKEN_NOT_EQUAL: res = (lv != rv); result_is_bool = 1; break;
        case TOKEN_LESS: res = (lv < rv); result_is_bool = 1; break;
        case TOKEN_LESS_EQUAL: res = (lv <= rv); result_is_bool = 1; break;
        case TOKEN_GREATER: res = (lv > rv); result_is_bool = 1; break;
        case TOKEN_GREATER_EQUAL: res = (lv >= rv); result_is_bool = 1; break;
        case TOKEN_AND:
        case TOKEN_OR:
        case TOKEN_XOR:
            /* Two booleans; two integers are done above, and a mixture is left for the compiler's error. */
            if ((node->left->type != AST_BOOLEAN && node->left->var_type != TYPE_BOOLEAN) ||
                (node->right->type != AST_BOOLEAN && node->right->var_type != TYPE_BOOLEAN)) {
                return node;
            }
            res = node->token->type == TOKEN_AND  ? (lv != 0) && (rv != 0)
                  : node->token->type == TOKEN_OR ? (lv != 0) || (rv != 0)
                                                  : (lv != 0) != (rv != 0);
            result_is_bool = 1;
            break;
        default: return node;
    }

    if (result_is_bool) return becomeBoolean(node, res != 0);
    return result_is_float ? becomeReal(node, res, result_is_single) : node;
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
    if (node->token->type == TOKEN_NOT) return becomeBoolean(node, v == 0);
    bool negative = node->token->type == TOKEN_MINUS, overflows;
    if (!negative && node->token->type != TOKEN_PLUS) return node;
    if (vf) return becomeReal(node, negative ? -v : v, vf == 2);
    Value value = evaluateCompileTimeValue(node->left);
    if (negative && (!pscalFoldIntegers(TOKEN_MINUS, makeInt(0), value, &value, &overflows) || overflows)) return node;
    return becomeInteger(node, value);
}

static AST* optimizeNode(AST* node) {
    if (!node || astNoRoomFor(node)) return NULL;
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
    astListChanged(node);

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

