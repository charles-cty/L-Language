#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *__wrap_malloc(size_t size);
void *__wrap_calloc(size_t count, size_t size);
void __wrap_free(void *pointer);
FILE *__wrap_fopen(const char *path, const char *mode);
int __wrap_fclose(FILE *file);

int main(int argc, char **argv) {
  if (argc < 2) return 4;
  if (strcmp(argv[1], "clean") == 0) {
    void *first = __wrap_malloc(7);
    if (!first) return 2;
    void *second = __wrap_calloc(3, 5);
    __wrap_free(first);
    if (!second) return 2;
    __wrap_free(second);
  } else if (strcmp(argv[1], "leak") == 0) {
    (void)__wrap_malloc(7);
  } else if (strcmp(argv[1], "double-free") == 0) {
    void *value = __wrap_malloc(7);
    __wrap_free(value);
    __wrap_free(value);
  } else if (strcmp(argv[1], "cleanup-allocation") == 0) {
    if (__wrap_malloc(7)) return 4;
    (void)__wrap_malloc(11);
  } else if (argc == 3 && strcmp(argv[1], "file-leak") == 0) {
    if (!__wrap_fopen(argv[2], "rb")) return 4;
  } else if (argc == 3 && strcmp(argv[1], "double-close") == 0) {
    FILE *file = __wrap_fopen(argv[2], "rb");
    if (!file) return 4;
    (void)__wrap_fclose(file);
    (void)__wrap_fclose(file);
  } else {
    return 4;
  }
  return 0;
}
