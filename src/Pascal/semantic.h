#ifndef PASCAL_SEMANTIC_H
#define PASCAL_SEMANTIC_H

#include "ast/ast.h"

void pascalPerformSemanticAnalysis(AST *root);
void pascalLowerUnit(AST *unitRoot);
/* The standard exception name as Free Pascal spells it, or NULL. */
const char *pascalExceptionCanonicalName(const char *name);

#endif /* PASCAL_SEMANTIC_H */
