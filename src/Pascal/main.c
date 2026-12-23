/*
 * Licensed under the Apache License, Version 2.0; see LICENSE.
 *
 * Earlier versions were released under the MIT License, and versions prior
 * to 2.22 under the Unlicense.
 */

#include "vm/vm_native.h"
#include "lexer/lexer.h"
#include "parser.h"
#include "Pascal/semantic.h"
#include "ast/ast.h"
#include "opt.h"
#include "core/types.h"
#include "core/utils.h"
#include "core/list.h"
#include "core/preproc.h"
#include "core/build_info.h"
#include "common/frontend_kind.h"
#include "common/pascal_state.h"
#include "core/globals.h"
#include "backend_ast/builtin.h"
#include "ext_builtins/dump.h"
#include "compiler/bytecode.h"
#include "compiler/bytecode_link.h"
#include "compiler/compiler.h"
#include "compiler/explore.h"
#include "vm/step.h"
#include "core/cache.h"
#include "core/bundle.h"
#include "symbol/symbol.h"
#include "common/path_virtualization.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <unistd.h>
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <fcntl.h>
#ifdef SDL
#include "core/sdl_headers.h"
#include PSCALI_SDL_TTF_HEADER
#endif
#include "vm/vm.h"
#include "vm/vm_fx_policy.h"
#include "ext_builtins/plugin_loader.h"
// ast.h is already included via globals.h or directly, no need for duplicate

static PSCAL_THREAD_LOCAL int s_vm_trace_head = 0;
/* --bundle: where the program goes as one executable; NULL to run it. */
static PSCAL_THREAD_LOCAL const char *s_bundle_out = NULL;
static PSCAL_THREAD_LOCAL int s_native_flag = 0;
static PSCAL_THREAD_LOCAL const char *s_explore_out = NULL;
/* --build: a bundle that also carries the program translated to C. */
static PSCAL_THREAD_LOCAL int s_build_flag = 0;

#ifndef PSCAL_NO_CLI_ENTRYPOINTS
static void pascalApplyBgRedirectionFromEnv(void) {
#if defined(PSCAL_TARGET_IOS)
    /* Avoid process-wide fd redirection on iOS; background jobs would steal the shell TTY. */
    return;
#endif
    const char *stdout_path = getenv("PSCALI_BG_STDOUT");
    const char *stdout_append = getenv("PSCALI_BG_STDOUT_APPEND");
    const char *stderr_path = getenv("PSCALI_BG_STDERR");
    const char *stderr_append = getenv("PSCALI_BG_STDERR_APPEND");

    if (stdout_path && *stdout_path) {
        int flags = O_CREAT | O_WRONLY | ((stdout_append && strcmp(stdout_append, "1") == 0) ? O_APPEND : O_TRUNC);
        int fd = open(stdout_path, flags, 0666);
        if (fd >= 0) {
            dup2(fd, STDOUT_FILENO);
            close(fd);
        }
    }
    if (stderr_path && *stderr_path) {
        int flags = O_CREAT | O_WRONLY | ((stderr_append && strcmp(stderr_append, "1") == 0) ? O_APPEND : O_TRUNC);
        int fd = open(stderr_path, flags, 0666);
        if (fd >= 0) {
            dup2(fd, STDERR_FILENO);
            close(fd);
        }
    } else if (stdout_path && *stdout_path && stderr_append && strcmp(stderr_append, "1") == 0) {
        dup2(STDOUT_FILENO, STDERR_FILENO);
    }
}
#endif

#if defined(PSCAL_TARGET_IOS)
static PSCAL_THREAD_LOCAL VM *s_sigint_vm = NULL;

static void pascalHandleSigint(int signo) {
    (void)signo;
    if (s_sigint_vm) {
        s_sigint_vm->abort_requested = true;
        s_sigint_vm->exit_requested = true;
    }
}

static void pascalInstallSigint(VM *vm) {
    s_sigint_vm = vm;
    /* iOS owns SIGINT centrally (kept BLOCKED on every thread; a foreground
     * Ctrl-C is consumed by the tool-runner sigwait catcher -> SIGUSR1 worker
     * poke -> siglongjmp, plus the VM abort flag this VM polls). Do NOT unblock
     * SIGINT or install a competing per-frontend handler here -- that reopened
     * the race that left SIGINT at SIG_DFL and killed the shell. Keeping
     * s_sigint_vm set is harmless. */
    (void)pascalHandleSigint;
}
#endif

typedef struct {
    size_t partial_match_len;
} CachedMessageScannerState;

static char* canonicalizePath(const char* path) {
    if (!path) {
        return NULL;
    }
#ifdef _WIN32
    char resolved[_MAX_PATH];
    if (_fullpath(resolved, path, _MAX_PATH)) {
        return _strdup(resolved);
    }
#else
    char* resolved = realpath(path, NULL);
    if (resolved) {
        return resolved;
    }
#endif
    return strdup(path);
}

static bool bufferContainsCachedMessage(const char *buf, size_t len, CachedMessageScannerState *state) {
    static const char cached_msg[] = "Loaded cached bytecode";
    const size_t needle_len = sizeof(cached_msg) - 1;

    if (!state || needle_len == 0) {
        return false;
    }

    size_t matched = state->partial_match_len;

    for (size_t i = 0; i < len; ++i) {
        const char c = buf[i];

        while (matched > 0 && c != cached_msg[matched]) {
            matched = 0;
        }

        if (c == cached_msg[matched]) {
            matched++;
            if (matched == needle_len) {
                state->partial_match_len = 0;
                return true;
            }
        } else {
            matched = 0;
        }
    }

    state->partial_match_len = matched;
    return false;
}

const char *PASCAL_USAGE =
    "Usage: pascal <options> <source_file> [program_parameters...]\n"
    "   Options:\n"
    "     -v                          Display version.\n"
    "     --dump-ast-json             Dump AST to JSON and exit.\n"
    "     --dump-bytecode             Dump compiled bytecode before execution.\n"
    "     --dump-bytecode-only        Dump compiled bytecode and exit (no execution).\n"
    "     --explore=FILE              Write every step of the compile to FILE as JSON (tokens, trees,\n"
    "                                 bytecode; \"-\" for standard output) and exit (no execution).\n"
    "     --step=FILE                 Write the VM's state to FILE as JSON before each instruction it stops at.\n"
    "     --step-from=FILE            Take how far to go next from FILE: step, line, over, out, run, ...\n"
    "     --dump-ext-builtins         List extended builtin inventory and exit.\n"
    "     --no-cache                  Compile fresh; neither read nor write cached bytecode.\n"
    "     --native                    Translate the program to C, compile it with the system C compiler\n"
    "                                 (cached in ~/.pscal/native_cache) and run that; the VM if it fails.\n"
    "     -O0                         Turn off compiler and VM optimizations (debugging, A/B timing); implies --no-cache.\n"
    "     --prune-cache               Remove cached bytecode whose source file is gone, then exit.\n"
    "     --verbose                 Print compilation/cache status messages.\n"
    "     --vm-trace-head=N           Trace first N VM instructions (also enabled by '{trace on}' in source).\n"
    "     --bundle [-o <out>]         Write the program as one executable (this frontend plus its bytecode)\n"
    "                                 instead of running it; <out> defaults to the source name without extension.\n"
    "     --build [-o <out>]          As --bundle, and the program translated to C and compiled with the system\n"
    "                                 C compiler goes in too; the executable runs that, with no compiler needed.\n"
    "   or: pascal (with no arguments to display version and usage)";

static const char *const kPascalCompilerId = "pascal";

/* --build, after the bundle is written from the pre-link `chunk`: link it as
 * loading the bundle will, translate and compile it, and append the library.
 * On failure nothing usable is left at `out`. */
static bool pascalBuildNative(const char *out, BytecodeChunk *chunk, bool verbose) {
    char err[256], lib[PATH_MAX + 64];
    bool ok = true;
    if (gPscalOptDisabled) {
        fprintf(stderr, "--build: -O0 is not supported yet; use --bundle\n");
        ok = false;
    } else if (!pscalLinkGlobalSlots(chunk, err, sizeof(err))) {
        fprintf(stderr, "--build: failed to link global slots: %s\n", err);
        ok = false;
    } else {
        ok = vmNativeBuildLibrary(chunk, procedure_table, verbose, lib, sizeof(lib)) &&
             pscalBundleAttachNative(out, lib);
    }
    if (!ok) unlink(out);
    return ok;
}

void initSymbolSystem(void) {
#ifdef DEBUG
    inserted_global_names = createList();
#endif
    globalSymbols = createHashTable();
    if (!globalSymbols) {
        fprintf(stderr, "FATAL: Failed to create global symbol hash table.\n");
        EXIT_FAILURE_HANDLER();
    }
    insertStandardStreamSymbols();
    insertPascalTextStreamSymbols();
    DEBUG_PRINT("[DEBUG MAIN] Created global symbol table %p.\n", (void*)globalSymbols);

    insertGlobalSymbol("TextAttr", TYPE_BYTE, NULL);
    Symbol *textAttrSym = lookupGlobalSymbol("TextAttr");
    if (textAttrSym) {
        insertGlobalAlias("CRT.TextAttr", textAttrSym);
    }
    syncTextAttrSymbol();

    constGlobalSymbols = createHashTable();
    if (!constGlobalSymbols) {
        fprintf(stderr, "FATAL: Failed to create constant symbol hash table.\n");
        EXIT_FAILURE_HANDLER();
    }
    
    procedure_table = createHashTable();
    if (!procedure_table) {
        fprintf(stderr, "FATAL: Failed to create procedure hash table.\n");
        EXIT_FAILURE_HANDLER();
    }
    current_procedure_table = procedure_table;
    DEBUG_PRINT("[DEBUG MAIN] Created procedure hash table %p.\n", (void*)procedure_table);
#ifdef SDL
    initializeTextureSystem();
#endif
}

/* Files the program's {$I file} directives read, for the bytecode cache key
 * (per run; per thread on iOS). */
static PSCAL_THREAD_LOCAL List *s_included_files = NULL;

static void noteProgramInclude(const char *path, void *ctx) {
    (void)ctx;
    if (!s_included_files) s_included_files = createList();
    if (!s_included_files) return;
    char *canonical = realpath(path, NULL);
    listAppend(s_included_files, canonical ? canonical : path);
    free(canonical);
}

/* The source's tokens, for --explore: the parser takes its own as it goes. */
static void exploreTokens(const char *source) {
    Lexer lexer;
    initLexer(&lexer, source);
    pscalExploreTokensBegin();
    for (;;) {
        Token *token = getNextToken(&lexer);
        if (!token) break;
        bool last = token->type == TOKEN_EOF;
        if (!last) {
            int at = pscalExploreOffset(token->line, token->column);
            /* A string's place is after its opening quote. */
            int quote = token->type == TOKEN_STRING_CONST && at > 0 && source[at - 1] == '\'' ? 1 : 0;
            pscalExploreToken(token->line, token->column - quote, at - quote, (int)lexer.pos - at + quote,
                              tokenTypeToString(token->type));
        }
        freeToken(token);
        if (last) break;
    }
    pscalExploreTokensEnd();
}

int runProgram(const char *source, const char *programName, const char *displayName,
               const char *frontend_path,
               int dump_ast_json_flag, int dump_bytecode_flag, int dump_bytecode_only_flag,
               int no_cache_flag, int verbose_flag) {
    if (globalSymbols == NULL) {
        fprintf(stderr, "Internal error: globalSymbols hash table is NULL at the start of runProgram.\n");
        EXIT_FAILURE_HANDLER();
    }

    gSuppressWriteSpacing = 1;
    gUppercaseBooleans = 1;

    /* Register built-in functions and procedures. */
    registerAllBuiltins();
    registerBuiltinFunction("mstreamappendbyte", AST_FUNCTION_DECL, NULL);

#ifdef DEBUG
    fprintf(stderr, "Completed all built-in registrations. About to init lexer.\n");
    fflush(stderr);
#endif

    BytecodeChunk chunk;
    initBytecodeChunk(&chunk);

    AST *GlobalAST = NULL;
    bool overall_success_status = false;
    int runerror_status = 0; /* Free Pascal's runtime error number, if one ended the run */
    bool interrupted = false;
    bool used_cache = false;
    bool bundle_written = false;

    // Note: stderr capture is handled at the top-level in main() only.
    // Avoid nested capture here to ensure early exits flush through main's handler.

    Lexer lexer;
    initLexer(&lexer, source);
    /* Nodes the parse makes take the {$Q}/{$R} switches around them. */
    pscalLexerSetNodeChecksActive(true);
    Parser parser;
    parser.lexer = &lexer;
    parser.current_token = getNextToken(&lexer);
    parser.current_unit_name_context = NULL;
    parser.dependency_paths = createList();
    if (s_included_files && parser.dependency_paths) {
        for (ListNode *node = s_included_files->head; node; node = node->next) {
            listAppend(parser.dependency_paths, node->value);
        }
    }
    parser.routine_depth = 0;
    parser.current_routine = NULL;
    parser.open_scope_count = 0;
    parser.top_declarations[0] = parser.top_declarations[1] = NULL;
    parser.prev_token_type = TOKEN_UNKNOWN;
    parser.prev_token_line = 0;
    parser.prev_token_column = 0;
    GlobalAST = buildProgramAST(&parser, &chunk);
    pscalLexerSetNodeChecksActive(false);
    if (parser.current_token) { freeToken(parser.current_token); parser.current_token = NULL; }

    if (GlobalAST && GlobalAST->type == AST_PROGRAM) {
        pscalExploreTree("parsed", GlobalAST);
        annotateTypes(GlobalAST, NULL, GlobalAST);
        bool initial_annotation_had_errors = pascal_semantic_error_count > 0;
        // Reset semantic error count so we don't double-count the same errors from the initial annotation pass
        // when they are re-checked in the second annotation pass inside pascalPerformSemanticAnalysis
        pascal_semantic_error_count = 0;

        int semantic_errors_before = pascal_semantic_error_count;
        pascalPerformSemanticAnalysis(GlobalAST);
        bool semantic_errors_increased = pascal_semantic_error_count > semantic_errors_before;
        pscalExploreTree("checked", GlobalAST);
        if ((initial_annotation_had_errors ||
             pascal_semantic_error_count > 0 ||
             pascal_parser_error_count > 0 ||
             semantic_errors_increased) &&
            !dump_ast_json_flag) {
            fprintf(stderr, "Compilation failed with errors.\n");
            overall_success_status = false;
        } else if (dump_ast_json_flag) {
            fprintf(stderr, "--- Dumping AST to JSON (stdout) ---\n");
            dumpASTJSON(GlobalAST, stdout);
            fprintf(stderr, "\n--- AST JSON Dump Complete (stderr print)---\n");
            overall_success_status = true;
        } else {
            GlobalAST = optimizePascalAST(GlobalAST);
            pscalExploreTree("optimized", GlobalAST);
            const char **dep_array = NULL;
            int dep_count = 0;
            if (parser.dependency_paths) {
                dep_count = listSize(parser.dependency_paths);
                if (dep_count > 0) {
                    dep_array = (const char**)malloc(sizeof(char*) * dep_count);
                    if (!dep_array) {
                        fprintf(stderr, "Out of memory while collecting unit dependencies.\n");
                        EXIT_FAILURE_HANDLER();
                    }
                    for (int i = 0; i < dep_count; ++i) {
                        dep_array[i] = listGet(parser.dependency_paths, i);
                    }
                }
            }

            /* A bundle takes the pre-link chunk a compile produces; a cached one comes back linked. */
            if (!no_cache_flag && !s_bundle_out) {
                used_cache = loadBytecodeFromCache(programName, kPascalCompilerId, frontend_path, dep_array, dep_count, &chunk);
                if (!used_cache && verbose_flag) {
                    fprintf(stderr, "Cache miss: %s\n", pscalCacheLastLoadError());
                }
            }
            if (dep_array) {
                free(dep_array);
                dep_array = NULL;
            }
            if (parser.dependency_paths) {
                freeList(parser.dependency_paths);
                parser.dependency_paths = NULL;
            }
            bool compilation_ok_for_vm = true;
            if (!used_cache) {
                if (dump_bytecode_flag) {
                    fprintf(stderr, "--- Compiling Main Program AST to Bytecode ---\n");
                }
                compilation_ok_for_vm = compileASTToBytecode(GlobalAST, &chunk);
                if (compilation_ok_for_vm) {
                    finalizeBytecode(&chunk);
                    if (!no_cache_flag) saveBytecodeToCache(programName, kPascalCompilerId, &chunk);
                    if (s_bundle_out) {
                        overall_success_status = pscalBundleWrite(s_bundle_out, programName, &chunk, NULL, 0);
                        bundle_written = true;
                        if (overall_success_status && s_build_flag) {
                            overall_success_status = pascalBuildNative(s_bundle_out, &chunk, verbose_flag != 0);
                        }
                    }
                }
                if (compilation_ok_for_vm && !bundle_written) {
                    // VM 2.0 Phase 2b (plan §5.7): link AFTER saving to cache,
                    // never before -- the cached .bc must always hold the
                    // pre-link (name-indexed) representation, so a later
                    // cache hit doesn't get linked twice (see compiler.c's
                    // compileASTToBytecode() comment for what goes wrong if
                    // it does). Must also run before the disassembly below,
                    // since that's what gives --dump-bytecode-only real slot
                    // names instead of raw pre-link indices.
                    char link_err[256];
                    if (!pscalLinkGlobalSlots(&chunk, link_err, sizeof(link_err))) {
                        fprintf(stderr, "Compiler error: failed to link global slots: %s\n", link_err);
                        compilation_ok_for_vm = false;
                    }
                }
                if (compilation_ok_for_vm && !bundle_written) {
                    if (verbose_flag) {
                        fprintf(stderr, "Compilation successful. Bytecode size: %d bytes, Constants: %d\n",
                                chunk.count, chunk.constants_count);
                    }
                    if (dump_bytecode_flag) {
                        const char* disasm_name = displayName ? bytecodeDisplayNameForPath(displayName)
                                              : (programName ? bytecodeDisplayNameForPath(programName) : "CompiledChunk");
                        disassembleBytecodeChunk(&chunk, disasm_name, procedure_table);
                        if (!dump_bytecode_only_flag) {
                            fprintf(stderr, "\n--- executing Program with VM ---\n");
                        }
                    }
                }
            } else {
                if (verbose_flag) {
                    fprintf(stderr, "Loaded cached bytecode. Bytecode size: %d bytes, Constants: %d\n",
                            chunk.count, chunk.constants_count);
                }
                if (dump_bytecode_flag) {
                    const char* disasm_name = displayName ? bytecodeDisplayNameForPath(displayName)
                                              : (programName ? bytecodeDisplayNameForPath(programName) : "CompiledChunk");
                    disassembleBytecodeChunk(&chunk, disasm_name, procedure_table);
                    if (!dump_bytecode_only_flag) {
                        fprintf(stderr, "\n--- executing Program with VM (cached) ---\n");
                    }
                }
            }

            if (compilation_ok_for_vm && !bundle_written) {
                restoreProcedureConstructorAliases(procedure_table);
                // VM 2.0 Phase 2a: the global-access cache side table
                // (chunk.caches) is allocated lazily by interpretBytecode()'s
                // prologue, always freshly calloc'd -- nothing to reset here
                // (unlike the old constants_capacity-sized global_symbol_cache
                // array this replaced, which existed by this point already).
            }

            if (bundle_written) {
                /* Written, or the reason reported, above: nothing runs. */
            } else if (compilation_ok_for_vm) {
                if (pscalExploreActive()) {
                    pscalExploreCode(&chunk, procedure_table);
                    overall_success_status = true;
                } else if (dump_bytecode_only_flag) {
                    overall_success_status = true;
                } else {
                    VM *vm = (VM *)calloc(1, sizeof(VM));
                    if (!vm) {
                        fprintf(stderr, "Out of memory while creating VM.\n");
                        overall_success_status = false;
                    } else {
                        initVM(vm);
                        vmInitTerminalState();
                        vmSetVerboseErrors(true);
                        if (s_vm_trace_head > 0) {
                            vm->trace_head_instructions = s_vm_trace_head;
                        } else if (source && strstr(source, "trace on")) {
                            vm->trace_head_instructions = 16;
                        }
                        bool step_ready = pscalStepAttach(vm);
#if defined(PSCAL_TARGET_IOS)
                        pascalInstallSigint(vm);
#endif
                        if (s_native_flag && !gPscalOptDisabled && vm->trace_head_instructions <= 0) {
                            vmNativePrepare(&chunk, procedure_table, verbose_flag != 0);
                        }
                        InterpretResult result_vm = !step_ready ? INTERPRET_COMPILE_ERROR :
                            interpretBytecode(vm, &chunk, globalSymbols, constGlobalSymbols, procedure_table, 0);
                        if (!step_ready) { /* Said why above. */
                            overall_success_status = false;
                        } else if (result_vm == INTERPRET_OK && !vmRunWasInterrupted(vm)) {
                            overall_success_status = true;
                        } else if (vmRunWasInterrupted(vm)) {
                            /* Ctrl-C or a kill: stopped, not failed. */
                            overall_success_status = false;
                            interrupted = true;
                        } else if (vmRunWasDenied(vm)) {
                            /* A --deny refusal: its one line is the report, not a crash. */
                            overall_success_status = false;
                            runerror_status = vmPascalExitStatus(vm);
                        } else {
                            fprintf(stderr, "--- VM execution Failed (%s) ---\n",
                                    result_vm == INTERPRET_RUNTIME_ERROR ? "Runtime Error" : "Compile Error (VM stage)");
                            overall_success_status = false;
                            runerror_status = vmPascalExitStatus(vm);
                            vmDumpStackInfo(vm);
                        }
#if defined(PSCAL_TARGET_IOS)
                        s_sigint_vm = NULL;
#endif
                        freeVM(vm);
                        free(vm);
                    }
                }
            } else {
                fprintf(stderr, "Compilation failed with errors.\n");
                overall_success_status = false;
            }
        }
            } else if (!dump_ast_json_flag) {
        fprintf(stderr, "Failed to build Program AST for execution.\n");
        overall_success_status = false;
    } else if (dump_ast_json_flag && (!GlobalAST || GlobalAST->type != AST_PROGRAM)) {
        fprintf(stderr, "Failed to build Program AST for JSON dump.\n");
        overall_success_status = false;
    }

    pscalExploreClose(overall_success_status);

    // No local stderr capture/restore here.

    if (parser.dependency_paths) {
        freeList(parser.dependency_paths);
        parser.dependency_paths = NULL;
    }

    freeBytecodeChunk(&chunk);
    /* Before the type table: a global's type_def can point into it. */
    if (globalSymbols) {
        freeHashTable(globalSymbols);
        globalSymbols = NULL;
    }
    if (constGlobalSymbols) {
        freeHashTable(constGlobalSymbols);
        constGlobalSymbols = NULL;
    }
    freeProcedureTable();
    freeTypeTableASTNodes();
    freeTypeTable();
#ifdef DEBUG
    if (inserted_global_names) {
        freeList(inserted_global_names);
        inserted_global_names = NULL;
    }
#endif
    if (GlobalAST) {
        freeAST(GlobalAST);
        GlobalAST = NULL;
    }
    pascalFreeUnitAsts();
    compilerResetState();
#ifdef SDL
    sdlCleanupAtExit();
#endif
    if (interrupted) {
        return 128 + SIGINT;
    }
    if (!overall_success_status && runerror_status > 0) {
        return runerror_status & 0xFF;
    }
    return overall_success_status ? EXIT_SUCCESS : EXIT_FAILURE;
}

// Consistent main function structure for argument parsing
// Top-level stderr capture state for clean-success suppression. On iOS two runs can be
// going at once in one process (`pascal a | pascal b`), and one closed the other's stream.
static PSCAL_THREAD_LOCAL FILE* s_stderr_tmp = NULL;
static PSCAL_THREAD_LOCAL int s_saved_stderr_fd = -1;
static PSCAL_THREAD_LOCAL int s_capture_active = 0;

static ssize_t pascalWriteStderr(const void *buf, size_t len) {
#if defined(PSCAL_TARGET_IOS) && !defined(VPROC_SHIM_DISABLED)
    return vprocWriteShim(STDERR_FILENO, buf, len);
#else
    return write(STDERR_FILENO, buf, len);
#endif
}

static void flushCapturedStderrAtExit(void) {
    if (!s_capture_active) return;
    fflush(stderr);
    int saved = s_saved_stderr_fd;
    FILE* tmp = s_stderr_tmp;
    s_capture_active = 0;
    s_saved_stderr_fd = -1;
    s_stderr_tmp = NULL;
    if (saved != -1) {
        dup2(saved, STDERR_FILENO);
        close(saved);
    }
    if (tmp) {
        rewind(tmp);
        char buf[4096]; size_t n;
        while ((n = fread(buf, 1, sizeof(buf), tmp)) > 0) {
            size_t total = 0;
            while (total < n) {
                ssize_t w = pascalWriteStderr(buf + total, n - total);
                if (w <= 0) {
                    total = n; // force exit outer loop on error
                    break;
                }
                total += (size_t)w;
            }
            if (total < n) break;
        }
        fclose(tmp);
    }
}

#ifndef PSCAL_PASCAL_ENTRY_SYMBOL
#define PSCAL_PASCAL_ENTRY_SYMBOL pascal_main
#endif

#define PAS_RETURN(value)                \
    do {                                 \
        int __rc = vmExitWithCleanup(value); \
        frontendPopKind(previousKind);   \
        return __rc;                     \
    } while (0)

int PSCAL_PASCAL_ENTRY_SYMBOL(int argc, char *argv[]) {
    /* Reset global Pascal state so repeated in-process runs start clean. */
    pascalInvalidateGlobalState();

    FrontendKind previousKind = frontendPushKind(FRONTEND_KIND_PASCAL);
    gPscalOptDisabled = false;
    pscalLexerResetOverflowChecksSeen();
    pscalLexerResetPackedSets();
    int dump_ast_json_flag = 0;
    int dump_bytecode_flag = 0;
    int dump_bytecode_only_flag = 0;
    int dump_ext_builtins_flag = 0;
    int verbose_flag = 0;
    int no_cache_flag = 0;
    int prune_cache_flag = 0;
    int bundle_flag = 0;
    const char *bundle_out = NULL;
    char *bundle_default_out = NULL;
    s_bundle_out = NULL;
    s_explore_out = NULL;
    pscalStepReset();
    const char *sourceFile = NULL;
    const char *programName = argv[0]; // Default program name to executable name
    int pscal_params_start_index = 0; // Will be set after source file is identified

    if (argc == 1) {
        printf("Pascal Version: %s (latest tag: %s)\n",
               pscal_program_version_string(), pscal_git_tag_string());
        printf("%s\n", PASCAL_USAGE);
        PAS_RETURN(EXIT_SUCCESS);
    }

    // Parse options first
    int i = 1;
    for (; i < argc; ++i) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            printf("%s\n", PASCAL_USAGE);
            PAS_RETURN(EXIT_SUCCESS);
        } else if (strcmp(argv[i], "-v") == 0) {
            printf("Pascal Version: %s (latest tag: %s)\n",
                   pscal_program_version_string(), pscal_git_tag_string());
            PAS_RETURN(EXIT_SUCCESS);
        } else if (strcmp(argv[i], "--dump-ast-json") == 0) {
            dump_ast_json_flag = 1;
        } else if (strcmp(argv[i], "--dump-bytecode") == 0) {
            dump_bytecode_flag = 1;
        } else if (strcmp(argv[i], "--dump-bytecode-only") == 0) {
            dump_bytecode_flag = 1;
            dump_bytecode_only_flag = 1;
        } else if (strncmp(argv[i], "--explore=", 10) == 0) {
            s_explore_out = argv[i] + 10;
            no_cache_flag = 1;
        } else if (pscalStepOption(argv[i])) {
            no_cache_flag = 1;
        } else if (strcmp(argv[i], "--dump-ext-builtins") == 0) {
            dump_ext_builtins_flag = 1;
        } else if (strcmp(argv[i], "--prune-cache") == 0) {
            prune_cache_flag = 1;
        } else if (strcmp(argv[i], "--no-cache") == 0) {
            no_cache_flag = 1;
        } else if (strcmp(argv[i], "-O0") == 0) {
            // Cached bytecode may come from an optimizing compile, so -O0
            // neither reads nor writes the cache.
            gPscalOptDisabled = true;
            no_cache_flag = 1;
        } else if (strcmp(argv[i], "-O") == 0 || strcmp(argv[i], "-O1") == 0) {
            gPscalOptDisabled = false;
        } else if (strcmp(argv[i], "--verbose") == 0) {
            verbose_flag = 1;
        } else if (strcmp(argv[i], "--bundle") == 0) {
            bundle_flag = 1;
        } else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
            bundle_out = argv[++i];
        } else if (strcmp(argv[i], "--native") == 0) {
            s_native_flag = 1;
        } else if (strcmp(argv[i], "--build") == 0) {
            bundle_flag = 1;
            s_build_flag = 1;
        } else if (strncmp(argv[i], "--vm-trace-head=", 16) == 0) {
            s_vm_trace_head = atoi(argv[i] + 16);
        } else if (pscalFxIsCliFlag(argv[i])) {
            const char *fx_value = (i + 1 < argc) ? argv[i + 1] : NULL;
            if (!pscalFxHandleCliFlag(argv[i], fx_value)) {
                PAS_RETURN(EXIT_FAILURE);
            }
            i++;
        } else if (pscalExtIsCliFlag(argv[i])) {
            const char *ext_value = (i + 1 < argc) ? argv[i + 1] : NULL;
            if (!pscalExtHandleCliFlag(argv[i], ext_value)) {
                PAS_RETURN(EXIT_FAILURE);
            }
            i++;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "Unknown option: %s\n", argv[i]);
            fprintf(stderr, "%s\n", PASCAL_USAGE);
            PAS_RETURN(EXIT_FAILURE);
        } else {
            // First non-option argument is the source file
            sourceFile = argv[i];
            programName = sourceFile; // Use actual filename for logs/dumps
            pscal_params_start_index = i + 1; // Next args are for the front end program
            break; // Stop parsing options, rest are program args
        }
    }

    if (dump_ext_builtins_flag) {
        registerExtendedBuiltins();
        extBuiltinDumpInventory(stdout);
        PAS_RETURN(EXIT_SUCCESS);
    }

    if (prune_cache_flag) {
        PAS_RETURN(pruneBytecodeCache(stdout, verbose_flag));
    }

    // If --dump-ast-json was specified but no source file yet, check next arg
    if (dump_ast_json_flag && !sourceFile) {
        if (i < argc && argv[i][0] != '-') { // Check if current argv[i] is a potential source file
            sourceFile = argv[i];
            programName = sourceFile;
            pscal_params_start_index = i + 1;
            i++; // Consume this argument
        } else {
            fprintf(stderr, "Error: --dump-ast-json requires a <source_file> argument.\n");
            PAS_RETURN(EXIT_FAILURE);
        }
    }


    if (!sourceFile) {
        fprintf(stderr, "Error: No source file specified.\n");
        fprintf(stderr, "%s\n", PASCAL_USAGE);
        PAS_RETURN(EXIT_FAILURE);
    }

    if (bundle_out && !bundle_flag) {
        fprintf(stderr, "Error: -o names the output of --bundle or --build.\n");
        PAS_RETURN(EXIT_FAILURE);
    }
    if (bundle_flag) {
        if (!pscalBundleTrailingArgs("pascal", argc, argv, pscal_params_start_index, &bundle_out)) {
            PAS_RETURN(EXIT_FAILURE);
        }
        pscal_params_start_index = argc;
        if (!bundle_out) {
            bundle_default_out = pscalBundleDefaultOutput(sourceFile);
            bundle_out = bundle_default_out;
        }
        s_bundle_out = bundle_out;
    }

    // Keep the path exactly as supplied on the command line for the
    // disassembly banner so it stays repo-relative and machine-independent
    // (matching the clike/rea frontends, which pass the raw argument). The
    // canonicalisation below is only for cache keying and reading the file.
    const char *display_source = programName;
    char* canonical_source_path = canonicalizePath(sourceFile);
    if (canonical_source_path) {
        sourceFile = canonical_source_path;
        programName = canonical_source_path;
    }
    gProgramPath = sourceFile;   /* ParamStr(0) */

    // Initialize core systems
    initSymbolSystem();

    char *source_buffer = NULL;
    FILE *file = fopen(sourceFile, "r");
    if (!file) {
        perror("Error opening source file");
        // Minimal cleanup if initSymbolSystem did very little before this point
        if (globalSymbols) freeHashTable(globalSymbols);
        if (constGlobalSymbols) freeHashTable(constGlobalSymbols);
        if (procedure_table) freeHashTable(procedure_table);
        if (canonical_source_path) free(canonical_source_path);
        PAS_RETURN(EXIT_FAILURE);
    }
    fseek(file, 0, SEEK_END);
    long fsize = ftell(file);
    rewind(file);
    source_buffer = malloc(fsize + 1);
    if (!source_buffer) {
        fprintf(stderr, "Memory allocation error reading file\n");
        fclose(file);
        if (globalSymbols) freeHashTable(globalSymbols);
        if (constGlobalSymbols) freeHashTable(constGlobalSymbols);
        if (procedure_table) freeHashTable(procedure_table);
        if (canonical_source_path) free(canonical_source_path);
        PAS_RETURN(EXIT_FAILURE);
    }
    size_t bytes_read = fread(source_buffer, 1, fsize, file);
    if (bytes_read != (size_t)fsize) {
        fprintf(stderr, "Error reading source file '%s'\n", sourceFile);
        free(source_buffer);
        fclose(file);
        if (globalSymbols) freeHashTable(globalSymbols);
        if (constGlobalSymbols) freeHashTable(constGlobalSymbols);
        if (procedure_table) freeHashTable(procedure_table);
        if (canonical_source_path) free(canonical_source_path);
        PAS_RETURN(EXIT_FAILURE);
    }
    source_buffer[fsize] = '\0';
    fclose(file);

    const char *defines[1] = {NULL};
    int define_count = 0;
#ifdef SDL
    defines[define_count++] = "SDL_ENABLED";
#endif
    char *preprocessed_source = preprocessConditionals(source_buffer, defines, define_count);
    {
        /* The program's own units and {$I file} includes are found beside it. */
        char program_dir[PATH_MAX];
        const char *slash = strrchr(sourceFile, '/');
        if (slash && (size_t)(slash - sourceFile) < sizeof(program_dir)) {
            memcpy(program_dir, sourceFile, (size_t)(slash - sourceFile));
            program_dir[slash - sourceFile] = '\0';
        } else {
            snprintf(program_dir, sizeof(program_dir), ".");
        }
        pscalSetPascalProgramDir(program_dir);
        if (s_included_files) {
            freeList(s_included_files);
            s_included_files = NULL;
        }
        char *included = expandPascalIncludes(preprocessed_source ? preprocessed_source : source_buffer,
                                              program_dir, noteProgramInclude, NULL);
        if (included) {
            free(preprocessed_source);
            preprocessed_source = included;
        }
    }
    {
        /* Free Pascal's {$IFDEF}/{$IF} conditionals, after PSCAL's #ifdef lines. */
        char *conditioned = preprocessPascalDirectives(preprocessed_source ? preprocessed_source : source_buffer);
        if (conditioned) {
            free(preprocessed_source);
            preprocessed_source = conditioned;
        }
    }
    const char *effective_source = preprocessed_source ? preprocessed_source : source_buffer;

    // Set up front end program's command-line parameters
    if (pscal_params_start_index < argc) {
        gParamCount = argc - pscal_params_start_index;
        gParamValues = &argv[pscal_params_start_index];
    } else {
        gParamCount = 0;
        gParamValues = NULL;
    }

    // Strict success mode capture (default ON; disable with PSCAL_STRICT_SUCCESS=0)
    int capture_stderr = 0;
    {
        int strict_success = 1; const char* strict_env = getenv("PSCAL_STRICT_SUCCESS");
        if (strict_env && *strict_env == '0') strict_success = 0;
        if (strict_success && !dump_ast_json_flag && !dump_bytecode_flag && !dump_bytecode_only_flag) {
            s_saved_stderr_fd = dup(STDERR_FILENO);
            s_stderr_tmp = tmpfile();
            if (s_stderr_tmp) { dup2(fileno(s_stderr_tmp), STDERR_FILENO); capture_stderr = 1; s_capture_active = 1; }
            atexit(flushCapturedStderrAtExit);
        }
    }

    // Call runProgram
    int result = EXIT_FAILURE;
    if (!s_explore_out || pscalExploreOpen(s_explore_out, "pascal", display_source, effective_source)) {
        if (s_explore_out) exploreTokens(effective_source);
        result = runProgram(effective_source, programName, display_source, argv[0], dump_ast_json_flag,
                            dump_bytecode_flag, dump_bytecode_only_flag, no_cache_flag, verbose_flag);
    }

    // Restore stderr and conditionally replay
    if (capture_stderr) {
        fflush(stderr);
        if (s_saved_stderr_fd != -1) { dup2(s_saved_stderr_fd, STDERR_FILENO); close(s_saved_stderr_fd); s_saved_stderr_fd = -1; }
        if (s_stderr_tmp) {
            rewind(s_stderr_tmp);
            // Scan buffer for non-whitespace or cached message
            int has_non_ws = 0, has_cached = 0; char buf[4096]; size_t n;
            CachedMessageScannerState cached_scan = {0};
            while ((n = fread(buf, 1, sizeof(buf), s_stderr_tmp)) > 0) {
                for (size_t i = 0; i < n; i++) {
                    char c = buf[i];
                    if (!(c == ' ' || c == '\t' || c == '\r' || c == '\n')) { has_non_ws = 1; break; }
                }
                if (!has_cached && bufferContainsCachedMessage(buf, n, &cached_scan)) {
                    has_cached = 1;
                }
                if (has_non_ws && has_cached) break;
            }
            // Decide replay: nonzero exit or cached or non-whitespace
            if (result != EXIT_SUCCESS || has_cached || has_non_ws) {
                rewind(s_stderr_tmp);
                while ((n = fread(buf, 1, sizeof(buf), s_stderr_tmp)) > 0) {
                    size_t total = 0;
                    while (total < n) {
                        ssize_t w = pascalWriteStderr(buf + total, n - total);
                        if (w <= 0) {
                            total = n;
                            break;
                        }
                        total += (size_t)w;
                    }
                    if (total < n) break;
                }
            }
            fclose(s_stderr_tmp);
            s_stderr_tmp = NULL;
        }
        s_capture_active = 0; // disable atexit replay; we've handled it
    }

    if (preprocessed_source) {
        free(preprocessed_source);
    }
    free(source_buffer); // Free the source code buffer
    if (canonical_source_path) {
        free(canonical_source_path);
    }
    s_bundle_out = NULL;
    s_build_flag = 0;
    free(bundle_default_out);
    PAS_RETURN(result);
}

#ifndef PSCAL_NO_CLI_ENTRYPOINTS
/* This executable is a bundle (core/bundle.h): run the program it carries, as
 * runProgram() runs a cached one, with every word after argv[0] its argument. */
static int pascalRunBundle(PscalBundle *bundle, int argc, char *argv[]) {
    pascalInvalidateGlobalState();
    FrontendKind previousKind = frontendPushKind(FRONTEND_KIND_PASCAL);
    initSymbolSystem();
    gParamCount = argc > 1 ? argc - 1 : 0;
    gParamValues = argc > 1 ? &argv[1] : NULL;
    gSuppressWriteSpacing = 1;
    gUppercaseBooleans = 1;
    registerAllBuiltins();
    registerBuiltinFunction("mstreamappendbyte", AST_FUNCTION_DECL, NULL);

    BytecodeChunk chunk;
    initBytecodeChunk(&chunk);
    int status = EXIT_FAILURE;
    if (pscalBundleLoadChunk(bundle, &chunk)) {
        if (bundle->native_size > 0) {
            char err[512];
            if (!vmNativeAttachEmbedded(&chunk, bundle->native_data, bundle->native_size, err, sizeof(err))) {
                fprintf(stderr, "%s: %s; running in the VM.\n", argv[0], err);
            }
        }
        VM *vm = (VM *)calloc(1, sizeof(VM));
        if (!vm) {
            fprintf(stderr, "Out of memory while creating VM.\n");
        } else {
            initVM(vm);
            vmInitTerminalState();
            vmSetVerboseErrors(true);
            InterpretResult result = interpretBytecode(vm, &chunk, globalSymbols, constGlobalSymbols, procedure_table, 0);
            if (vmRunWasInterrupted(vm)) {
                status = 128 + SIGINT;
            } else if (result == INTERPRET_OK) {
                status = EXIT_SUCCESS;
            } else if (vmRunWasDenied(vm)) {
                /* A --deny refusal: its one line is the report, not a crash. */
                if (vmPascalExitStatus(vm) > 0) status = vmPascalExitStatus(vm) & 0xFF;
            } else {
                fprintf(stderr, "--- VM execution Failed (%s) ---\n",
                        result == INTERPRET_RUNTIME_ERROR ? "Runtime Error" : "Compile Error (VM stage)");
                vmDumpStackInfo(vm);
                if (vmPascalExitStatus(vm) > 0) status = vmPascalExitStatus(vm) & 0xFF;
            }
            freeVM(vm);
            free(vm);
        }
    }
    freeBytecodeChunk(&chunk);
    pscalBundleFree(bundle);
#ifdef SDL
    sdlCleanupAtExit();
#endif
    PAS_RETURN(status);
}
#endif

#ifndef PSCAL_NO_CLI_ENTRYPOINTS
int main(int argc, char *argv[]) {
    pascalApplyBgRedirectionFromEnv();
    PscalBundle bundle;
    int bundled = pscalBundleOpenSelf(FRONTEND_KIND_PASCAL, &bundle);
    if (bundled < 0) return EXIT_FAILURE;
    if (bundled > 0) return pascalRunBundle(&bundle, argc, argv);
    return PSCAL_PASCAL_ENTRY_SYMBOL(argc, argv);
}
#endif
