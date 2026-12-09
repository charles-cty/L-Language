#ifndef L_RUNTIME_H
#define L_RUNTIME_H
#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <sys/resource.h>
#include <sys/stat.h>

typedef enum { L_UNIT, L_BOOL, L_I64, L_NAT, L_VECTOR, L_PRODUCT, L_RESULT, L_STRING } LTag;
typedef struct LValue LValue;
struct LValue { LTag tag; int64_t number; size_t length; LValue *items; };
typedef struct LAllocation LAllocation;
struct LAllocation { LAllocation *previous; LValue *items; };
typedef struct LArena LArena;
struct LArena { LAllocation *top; LArena *previous; };
static LArena *l_active_arenas;
typedef struct LFile LFile;
struct LFile { FILE *handle; LFile *previous; };
static LFile *l_active_files;
typedef struct { size_t steps, allocated, step_limit, element_limit, depth; } LContext;
typedef enum { OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_LT, OP_LE, OP_GT, OP_GE,
  OP_EQ, OP_MAX, OP_MIN, OP_AND, OP_OR } LOp;

static void l_arena_clear(LArena *arena) {
  while (arena->top) {
    LAllocation *entry = arena->top;
    arena->top = entry->previous;
    free(entry->items);
    free(entry);
  }
  l_active_arenas = arena->previous;
}
static void l_arena_open(LArena *arena) {
  arena->top = NULL;
  arena->previous = l_active_arenas;
  l_active_arenas = arena;
}
// The process owns all arenas. A failure terminates without running user code.
static void l_fail(const char *message) {
  while (l_active_files) {
    fclose(l_active_files->handle);
    l_active_files=l_active_files->previous;
  }
  while (l_active_arenas) l_arena_clear(l_active_arenas);
  fprintf(stderr, "%s\n", message);
  exit(2);
}
static void l_tick(LContext *ctx) {
  if (ctx->steps == ctx->step_limit) l_fail("ResourceExhausted: step budget");
  ctx->steps++;
}
static void l_check_stack(size_t required) {
  struct rlimit limit;
  if (getrlimit(RLIMIT_STACK,&limit)!=0) l_fail("ResourceExhausted: cannot establish native stack limit");
  if (limit.rlim_cur!=RLIM_INFINITY && (uint64_t)required>(uint64_t)limit.rlim_cur)
    l_fail("ResourceExhausted: native stack budget");
}
static LValue l_unit(void) { return (LValue){ .tag = L_UNIT }; }
static void l_check_length(LValue value, int64_t count) {
  if (count<0 || (uint64_t)count!=value.length) l_fail("ShapeMismatch");
}
static LValue l_number(LTag tag, int64_t n) {
  if (tag == L_NAT && n < 0) l_fail("DomainError: negative Nat");
  return (LValue){ .tag = tag, .number = n };
}
static LValue l_bool(bool b) { return (LValue){ .tag = L_BOOL, .number = b }; }
static bool l_truth(LValue v) {
  if (v.tag != L_BOOL) l_fail("expected Bool");
  return v.number != 0;
}
static LValue l_array(LContext *ctx, LArena *arena, size_t n, bool charge) {
  if (n > SIZE_MAX / sizeof(LValue)) l_fail("ResourceExhausted: allocation size");
  if (charge) {
    if (n > ctx->element_limit - ctx->allocated) l_fail("ResourceExhausted: element budget");
    ctx->allocated += n;
  }
  LValue result = { .tag = L_VECTOR, .length = n, .items = NULL };
  if (!n) return result;
  LAllocation *entry = malloc(sizeof *entry);
  if (!entry) l_fail("ResourceExhausted: allocation record");
  entry->items = calloc(n, sizeof(LValue));
  if (!entry->items) { free(entry); l_fail("ResourceExhausted: allocation"); }
  entry->previous = arena->top;
  arena->top = entry;
  result.items = entry->items;
  return result;
}
static LValue l_copy(LContext *ctx, LArena *dst, LValue value) {
  if (value.tag != L_VECTOR && value.tag != L_PRODUCT && value.tag != L_RESULT && value.tag!=L_STRING) return value;
  LValue result = l_array(ctx, dst, value.length, false);
  result.tag=value.tag; result.number=value.number;
  for (size_t i = 0; i < value.length; i++) {
    result.items[i] = l_copy(ctx,dst,value.items[i]);
  }
  return result;
}
static LValue l_product(LContext *ctx, LArena *arena, size_t count) {
  LValue result=l_array(ctx,arena,count,true);result.tag=L_PRODUCT;return result;
}
static LValue l_result(LContext *ctx, LArena *arena, bool ok, LValue payload) {
  LValue result=l_array(ctx,arena,1,true);result.tag=L_RESULT;result.number=ok;result.items[0]=payload;return result;
}
static LValue l_project(LValue value, size_t index) {
  if ((value.tag!=L_PRODUCT && value.tag!=L_RESULT) || index>=value.length) l_fail("invalid aggregate projection");
  return value.items[index];
}
static bool l_is_ok(LValue value) {
  if (value.tag!=L_RESULT) l_fail("match requires a Result");
  return value.number!=0;
}
static LValue l_string(LContext *ctx, LArena *arena, const char *bytes, size_t count) {
  LValue value=l_array(ctx,arena,count,true);
  value.tag=L_STRING;
  for (size_t i=0;i<count;i++) value.items[i]=l_number(L_NAT,(unsigned char)bytes[i]);
  return value;
}
static char *l_path(LContext *ctx, LArena *arena, LValue value) {
  if (value.tag!=L_STRING || value.length==SIZE_MAX) l_fail("invalid String path");
  // Store the temporary path in the existing arena's allocation list.
  LValue storage=l_array(ctx,arena,value.length+1,false);
  char *path=(char *)storage.items;
  for (size_t i=0;i<value.length;i++) {
    int64_t byte=value.items[i].number;
    if (!byte) l_fail("DomainError: path contains NUL");
    path[i]=(char)byte;
  }
  path[value.length]=0;
  return path;
}
static void l_file_close(LFile *file) {
  l_active_files=file->previous;
  if (fclose(file->handle)!=0) l_fail("IoError");
}
static LValue l_read_file(LContext *ctx, LArena *arena, LValue path_value) {
  char *path=l_path(ctx,arena,path_value);
  FILE *handle=fopen(path,"rb");
  if (!handle) l_fail("IoError");
  LFile file={handle,l_active_files};l_active_files=&file;
  struct stat status;
  if (fstat(fileno(handle),&status)!=0 || !S_ISREG(status.st_mode)) l_fail("IoError");
  if (fseek(handle,0,SEEK_END)!=0) l_fail("IoError");
  long size=ftell(handle);
  if (size<0 || fseek(handle,0,SEEK_SET)!=0) l_fail("IoError");
  LValue result=l_array(ctx,arena,(size_t)size,true);
  for (size_t i=0;i<result.length;i++) {
    int byte=fgetc(handle);
    if (byte==EOF) l_fail("IoError");
    result.items[i]=l_number(L_NAT,byte);
  }
  l_file_close(&file);
  return result;
}
static LValue l_write_file(LContext *ctx, LArena *arena, LValue path_value, LValue bytes) {
  for (size_t i=0;i<bytes.length;i++) {
    if (bytes.items[i].tag!=L_NAT || bytes.items[i].number<0 || bytes.items[i].number>255)
      l_fail("DomainError: byte outside 0..255");
  }
  char *path=l_path(ctx,arena,path_value);
  FILE *handle=fopen(path,"wb");
  if (!handle) l_fail("IoError");
  LFile file={handle,l_active_files};l_active_files=&file;
  for (size_t i=0;i<bytes.length;i++) if(fputc((int)bytes.items[i].number,handle)==EOF) l_fail("IoError");
  l_file_close(&file);
  return l_unit();
}
static LValue l_snapshot(LContext *ctx, LArena *dst, LValue value) {
  LValue result=l_array(ctx,dst,value.length,true);
  for (size_t i=0;i<value.length;i++) result.items[i]=value.items[i];
  return result;
}
static LValue l_view(LValue value, size_t lo, size_t hi) {
  if (lo>hi || hi>value.length) l_fail("BoundsError");
  return (LValue){ .tag=L_VECTOR, .length=hi-lo, .items=hi>lo ? value.items+lo : NULL };
}
static LValue l_fill(LValue view, LValue value) {
  for (size_t i=0;i<view.length;i++) view.items[i]=value;
  return l_unit();
}
static bool l_equal(LValue a, LValue b) {
  if (a.tag != b.tag) return false;
  if (a.tag != L_VECTOR && a.tag!=L_PRODUCT && a.tag!=L_RESULT && a.tag!=L_STRING) return a.number == b.number;
  if (a.tag==L_RESULT && a.number!=b.number) return false;
  if (a.length != b.length) return false;
  for (size_t i = 0; i < a.length; i++) {
    if (!l_equal(a.items[i],b.items[i])) return false;
  }
  return true;
}
static LValue l_scalar(LOp op, LValue a, LValue b) {
  int64_t x = a.number, y = b.number, z = 0;
  if (a.tag != b.tag) l_fail("operand type mismatch");
  if (a.tag==L_STRING && op==OP_EQ) return l_bool(l_equal(a,b));
  switch (op) {
  case OP_ADD:
    if ((y > 0 && x > INT64_MAX-y) || (y < 0 && x < INT64_MIN-y)) l_fail("Overflow");
    z = x+y; break;
  case OP_SUB:
    if ((y < 0 && x > INT64_MAX+y) || (y > 0 && x < INT64_MIN+y)) l_fail("Overflow");
    z = x-y; break;
  case OP_MUL:
    if (x > 0) {
      if ((y > 0 && x > INT64_MAX/y) || (y < 0 && y < INT64_MIN/x)) l_fail("Overflow");
    } else if (x < 0) {
      if ((y > 0 && x < INT64_MIN/y) || (y < 0 && y < INT64_MAX/x)) l_fail("Overflow");
    }
    z = x*y; break;
  case OP_DIV:
    if (!y) l_fail("DivisionByZero");
    if (x == INT64_MIN && y == -1) l_fail("Overflow");
    z = x/y; break;
  case OP_LT: return l_bool(x<y);
  case OP_LE: return l_bool(x<=y);
  case OP_GT: return l_bool(x>y);
  case OP_GE: return l_bool(x>=y);
  case OP_EQ: return l_bool(x==y);
  case OP_MAX: z = x>y ? x : y; break;
  case OP_MIN: z = x<y ? x : y; break;
  case OP_AND: return l_bool(x && y);
  case OP_OR: return l_bool(x || y);
  }
  return l_number(a.tag,z);
}
static LValue l_binary(LContext *ctx, LArena *arena, LOp op, LValue a, LValue b) {
  if (a.tag != L_VECTOR && b.tag != L_VECTOR) return l_scalar(op,a,b);
  size_t n = a.tag == L_VECTOR ? a.length : b.length;
  if (a.tag == L_VECTOR && b.tag == L_VECTOR && a.length != b.length) l_fail("ShapeMismatch");
  LValue result = l_array(ctx,arena,n,true);
  for (size_t i=0; i<n; i++) result.items[i] = l_scalar(op,
    a.tag == L_VECTOR ? a.items[i] : a, b.tag == L_VECTOR ? b.items[i] : b);
  return result;
}
static LValue l_negate(LContext *ctx, LArena *arena, LValue x) {
  if (x.tag == L_VECTOR) {
    LValue out=l_array(ctx,arena,x.length,true);
    for (size_t i=0;i<x.length;i++) out.items[i]=l_scalar(OP_SUB,l_number(x.items[i].tag,0),x.items[i]);
    return out;
  }
  return l_scalar(OP_SUB,l_number(x.tag,0),x);
}
static LValue l_index_one(LValue x, LValue index) {
  if (index.number < 0 || (uint64_t)index.number >= x.length) l_fail("BoundsError");
  return x.items[(size_t)index.number];
}
static LValue l_index(LContext *ctx, LArena *arena, LValue x, LValue index) {
  if (index.tag != L_VECTOR) return l_index_one(x,index);
  LValue result=l_array(ctx,arena,index.length,true);
  for (size_t i=0;i<index.length;i++) result.items[i]=l_index_one(x,index.items[i]);
  return result;
}
static LValue l_reduce(LOp op, LValue seed, LValue xs) {
  for (size_t i=xs.length;i>0;i--) seed=l_scalar(op,xs.items[i-1],seed);
  return seed;
}
static LValue l_compress(LContext *ctx, LArena *arena, LValue mask, LValue xs) {
  if (mask.length != xs.length) l_fail("ShapeMismatch");
  size_t count=0;
  for (size_t i=0;i<mask.length;i++) if (l_truth(mask.items[i])) count++;
  LValue result=l_array(ctx,arena,count,true);
  size_t j=0;
  for (size_t i=0;i<mask.length;i++) if (l_truth(mask.items[i])) result.items[j++]=xs.items[i];
  return result;
}
static LValue l_slice(LContext *ctx, LArena *arena, LValue k, LValue xs, bool drop) {
  if (k.number<0 || (uint64_t)k.number>xs.length) l_fail("BoundsError");
  size_t start=drop ? (size_t)k.number : 0;
  size_t count=drop ? xs.length-(size_t)k.number : (size_t)k.number;
  LValue result=l_array(ctx,arena,count,true);
  for (size_t i=0;i<count;i++) result.items[i]=xs.items[start+i];
  return result;
}
static LValue l_concat(LContext *ctx, LArena *arena, LValue a, LValue b) {
  if (a.length>SIZE_MAX-b.length) l_fail("ResourceExhausted: concat size");
  LValue result=l_array(ctx,arena,a.length+b.length,true);
  for (size_t i=0;i<a.length;i++) result.items[i]=a.items[i];
  for (size_t i=0;i<b.length;i++) result.items[a.length+i]=b.items[i];
  return result;
}
static LValue l_order(LContext *ctx, LArena *arena, LValue xs, bool grade) {
  LValue order=l_array(ctx,arena,xs.length,true);
  for (size_t i=0;i<xs.length;i++) order.items[i]=l_number(L_NAT,(int64_t)i);
  // Stable insertion sort has an explicit work budget for every inner step.
  for (size_t i=1;i<xs.length;i++) {
    LValue key=order.items[i]; size_t j=i;
    while (j>0 && xs.items[(size_t)order.items[j-1].number].number > xs.items[(size_t)key.number].number) {
      l_tick(ctx); order.items[j]=order.items[j-1]; j--;
    }
    order.items[j]=key;
  }
  if (!grade) for (size_t i=0;i<xs.length;i++) order.items[i]=xs.items[(size_t)order.items[i].number];
  return order;
}
static void l_print(LValue v) {
  switch(v.tag) {
  case L_UNIT: fputs("()",stdout); break;
  case L_BOOL: fputs(v.number ? "true" : "false",stdout); break;
  case L_I64: case L_NAT: printf("%lld",(long long)v.number); break;
  case L_VECTOR:
    putchar('[');
    for (size_t i=0;i<v.length;i++) { if(i) putchar(','); l_print(v.items[i]); }
    putchar(']'); break;
  case L_PRODUCT:
    putchar('(');
    for (size_t i=0;i<v.length;i++) {if(i)putchar(',');l_print(v.items[i]);}
    putchar(')');break;
  case L_RESULT:
    fputs(v.number ? "Ok(" : "Err(",stdout);l_print(v.items[0]);putchar(')');break;
  case L_STRING:
    putchar('"');
    for (size_t i=0;i<v.length;i++) {
      unsigned byte=(unsigned)v.items[i].number;
      switch(byte) {
      case '"': fputs("\\\"",stdout);break;
      case '\\': fputs("\\\\",stdout);break;
      case '\n': fputs("\\n",stdout);break;
      case '\r': fputs("\\r",stdout);break;
      case '\t': fputs("\\t",stdout);break;
      case '\b': fputs("\\b",stdout);break;
      case '\f': fputs("\\f",stdout);break;
      default: if(byte<32)printf("\\u%04x",byte);else putchar((int)byte);break;
      }
    }
    putchar('"');break;
  }
}
#endif
