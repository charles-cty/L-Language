#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Link-time wrappers observe allocations made by generated L code. The fixed
   tables keep tracking and cleanup checks independent of the tested allocator. */
static void *allocations[16384];
static FILE *files[32];
static size_t allocation_count, file_count, attempts, opened, closed;
static size_t fail_at, close_fail_at, failed_kind, close_failed;
static size_t allocations_at_failure, files_at_failure;

void *__real_malloc(size_t size);
void *__real_calloc(size_t count, size_t size);
void __real_free(void *pointer);
FILE *__real_fopen(const char *path, const char *mode);
int __real_fclose(FILE *file);

static void tracker_error(const char *message) {
  fprintf(stderr, "L_FAULT_ERROR %s\n", message);
  _Exit(3);
}

static size_t setting(const char *name) {
  const char *value = getenv(name);
  if (!value || !*value) return 0;
  size_t result = 0;
  for (const char *digit = value; *digit; digit++) {
    if (*digit < '0' || *digit > '9' ||
        result > (SIZE_MAX - (size_t)(*digit - '0')) / 10)
      tracker_error("invalid fault ordinal");
    result = result * 10 + (size_t)(*digit - '0');
  }
  return result;
}

static void report(void) {
  if (allocation_count) tracker_error("live allocations at exit");
  if (file_count) tracker_error("open files at exit");
  fprintf(stderr,
          "L_FAULT_REPORT attempts=%zu failed_kind=%zu allocations=%zu files=%zu "
          "allocations_at_failure=%zu files_at_failure=%zu opened=%zu closed=%zu "
          "close_failed=%zu\n",
          attempts, failed_kind, allocation_count, file_count,
          allocations_at_failure, files_at_failure, opened, closed, close_failed);
}

__attribute__((constructor)) static void initialize(void) {
  fail_at = setting("L_TEST_ALLOC_FAIL_AT");
  close_fail_at = setting("L_TEST_CLOSE_FAIL_AT");
  if (atexit(report) != 0) tracker_error("cannot register exit check");
}

static bool fail_allocation(size_t kind) {
  if (failed_kind) tracker_error("allocation during failure cleanup");
  attempts++;
  if (attempts != fail_at) return false;
  failed_kind = kind;
  allocations_at_failure = allocation_count;
  files_at_failure = file_count;
  errno = ENOMEM;
  return true;
}

static void *track(void *pointer) {
  if (!pointer) tracker_error("host allocation failed outside injected ordinal");
  if (allocation_count == sizeof allocations / sizeof *allocations)
    tracker_error("allocation table capacity");
  allocations[allocation_count++] = pointer;
  return pointer;
}

void *__wrap_malloc(size_t size) {
  if (fail_allocation(1)) return NULL;
  return track(__real_malloc(size));
}

void *__wrap_calloc(size_t count, size_t size) {
  if (fail_allocation(2)) return NULL;
  return track(__real_calloc(count, size));
}

void __wrap_free(void *pointer) {
  if (!pointer) return;
  for (size_t index = 0; index < allocation_count; index++) {
    if (allocations[index] == pointer) {
      allocations[index] = allocations[--allocation_count];
      __real_free(pointer);
      return;
    }
  }
  tracker_error("duplicate or untracked free");
}

FILE *__wrap_fopen(const char *path, const char *mode) {
  FILE *file = __real_fopen(path, mode);
  if (!file) return NULL;
  if (file_count == sizeof files / sizeof *files) tracker_error("file table capacity");
  files[file_count++] = file;
  opened++;
  return file;
}

int __wrap_fclose(FILE *file) {
  for (size_t index = 0; index < file_count; index++) {
    if (files[index] == file) {
      files[index] = files[--file_count];
      int result = __real_fclose(file);
      closed++;
      if (closed == close_fail_at) {
        close_failed++;
        errno = EIO;
        return EOF;
      }
      return result;
    }
  }
  tracker_error("duplicate or untracked close");
  return EOF;
}
