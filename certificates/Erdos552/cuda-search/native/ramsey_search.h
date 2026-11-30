#ifndef RAMSEY_SEARCH_H
#define RAMSEY_SEARCH_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    uint64_t ranks;
    uint64_t counters[10];
    double seconds;
} RamseyReport;

/* Returns zero on success. Each call writes the complete scan to path.
   On failure report is zeroed, path is preserved, and a nonempty error
   buffer receives a NUL-terminated diagnostic. All functions are blocking. */
int ramsey_puncture(int defect, int shape, int shard, int shards, int first, int tasks,
                    const char *path, RamseyReport *report, char *error, size_t error_size);
int ramsey_layers(int b, int shard, int shards, int tasks, const char *path, RamseyReport *report,
                  char *error, size_t error_size);

int ramsey_rulers(int shape, int shard, int shards, int first, int tasks, const char *path,
                  RamseyReport *report, char *error, size_t error_size);

#ifdef __cplusplus
}
#endif
#endif
