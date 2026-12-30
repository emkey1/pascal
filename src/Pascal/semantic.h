#ifndef PASCAL_SEMANTIC_H
#define PASCAL_SEMANTIC_H

#include "ast/ast.h"

/* To be called before the tree's names get their types. */
void pascalNameFields(AST *root);
void pascalPerformSemanticAnalysis(AST *root);
void pascalLowerUnit(AST *unitRoot);
/* The `absolute` variables of a unit's interface stand for others in every file read after it, until they are forgotten. */
void pascalShareAbsoluteVariables(AST *interface_declarations);
void pascalForgetAbsoluteVariables(void);
/* The standard exception name as Free Pascal spells it, or NULL. */
const char *pascalExceptionCanonicalName(const char *name);

#endif /* PASCAL_SEMANTIC_H */
