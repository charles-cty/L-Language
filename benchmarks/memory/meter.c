#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>

/* The cases use the direct backend. Only arena records use malloc.
   Counters include requested bytes, without allocator rounding. */
typedef struct {
  void *address;
  size_t bytes;
  size_t kind;
} Request;
static Request live[1024];
static size_t used, current[2], peak[2], requests, moved;

void *__real_malloc(size_t);
void *__real_calloc(size_t,size_t);
void __real_free(void *);
void *__real_memmove(void *,const void *,size_t);

static void *track(void *p,size_t n,size_t kind) {
  if(!p) return NULL;
  if(used==sizeof live/sizeof *live || n>SIZE_MAX-current[kind]) abort();
  live[used++]=(Request){p,n,kind};
  current[kind]+=n;
  if(peak[kind]<current[kind]) peak[kind]=current[kind];
  requests++;
  return p;
}

void *__wrap_malloc(size_t size) {
  return track(__real_malloc(size),size,0);
}
void *__wrap_calloc(size_t count,size_t size) {
  if(count && size>SIZE_MAX/count) abort();
  return track(__real_calloc(count,size),count*size,1);
}
void __wrap_free(void *p) {
  if(!p) return;
  for(size_t i=0;i<used;i++) if(live[i].address==p) {
    current[live[i].kind]-=live[i].bytes;
    live[i]=live[--used];
    __real_free(p);
    return;
  }
  abort();
}
void *__wrap_memmove(void *dst,const void *src,size_t n) {
  if(n>SIZE_MAX-moved) abort();
  moved+=n;
  return __real_memmove(dst,src,n);
}
__attribute__((destructor)) static void report(void) {
  if(used) abort();
  fprintf(stderr,"%zu\t%zu\t%zu\t%zu\n",requests,peak[0],peak[1],moved);
}
