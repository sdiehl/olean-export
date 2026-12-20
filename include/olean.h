/* C API of the olean library (crates/olean-ffi).
 *
 * Functions that return a pointer return NULL on failure, and olean_error() then gives
 * the reason. Strings are UTF-8 and freed with olean_string_free, tables with
 * olean_table_free. A library may be read from several threads at once.
 */
#ifndef OLEAN_H
#define OLEAN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct olean_lib olean_lib;
typedef struct olean_table olean_table;

/* The Arrow C data interface, https://arrow.apache.org/docs/format/CDataInterface.html */
struct ArrowSchema;
struct ArrowArray;

/* The last failure on this thread, valid until the next one. */
const char *olean_error(void);
void olean_string_free(char *s);

/* Read oleans from Lean releases this build does not know, for the whole process. */
void olean_allow_unknown_lean(bool yes);

/* Load modules and their imports from the directories of `search`, or from LEAN_PATH if
 * there are none. */
olean_lib *olean_load(const char *const *search, size_t n_search,
                      const char *const *roots, size_t n_roots);
void olean_free(olean_lib *lib);

char *olean_lean_version(const olean_lib *lib);
size_t olean_len(const olean_lib *lib);
bool olean_contains(const olean_lib *lib, const char *name);

/* One row per declaration. Types are printed for reading. */
#define OLEAN_EXACT 1u  /* add type_exact, types with nothing left out */
#define OLEAN_VALUES 2u /* add value, the bodies and proofs */
/* Printed terms stop after max_chars characters, if not 0. */
olean_table *olean_declarations(const olean_lib *lib, uint32_t flags, size_t max_chars);
/* One row per use of a declaration by another, as row numbers of olean_declarations. */
olean_table *olean_dependencies(const olean_lib *lib);
olean_table *olean_modules(const olean_lib *lib);
olean_table *olean_imports(const olean_lib *lib);

size_t olean_table_len(const olean_table *table);
/* A table as one struct array. Each call gives a new export sharing the table's memory,
 * which stays alive until every export is released. Free the returned structs with the
 * functions below, whether or not a consumer moved their contents out. */
struct ArrowArray *olean_table_array(const olean_table *table);
struct ArrowSchema *olean_table_schema(const olean_table *table);
void olean_array_free(struct ArrowArray *array);
void olean_schema_free(struct ArrowSchema *schema);
void olean_table_free(olean_table *table);

/* JSON. Terms are named by ids, to pass to the olean_expr functions. */
char *olean_declaration(const olean_lib *lib, const char *name);
char *olean_expr(const olean_lib *lib, uint32_t id);
char *olean_expr_constants(const olean_lib *lib, uint32_t id);
char *olean_extensions(const olean_lib *lib, const char *module);
char *olean_file_extensions(const char *path);

/* Text, for reading if `pretty` and exact otherwise. */
char *olean_declaration_str(const olean_lib *lib, const char *name, bool pretty,
                            size_t max_chars);
char *olean_expr_str(const olean_lib *lib, uint32_t id, bool pretty, size_t max_chars);

#ifdef __cplusplus
}
#endif

#endif
