#ifndef PASCAL_SEMANTIC_H
#define PASCAL_SEMANTIC_H

#include "ast/ast.h"

void pascalPerformSemanticAnalysis(AST *root);
void pascalLowerUnit(AST *unitRoot);

#endif /* PASCAL_SEMANTIC_H */
