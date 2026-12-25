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

typedef enum { L_UNIT, L_BOOL, L_I64, L_NAT, L_VECTOR, L_PRODUCT, L_STRING, L_MATRIX, L_STORAGE, L_CLOSURE, L_RECORD, L_SUM, L_EFFECT, L_STORE, L_RESUMPTION, L_REFERENCE } LTag;
typedef struct LHandler LHandler;
typedef struct LArena LArena;
typedef struct LValue LValue;
typedef struct LContext LContext;
typedef struct LMFrame LMFrame;
typedef LMFrame *(*LMFactory)(LContext *,LArena *,LMFrame *,LValue *,LValue *,size_t);
typedef LValue (*LDispatch)(LContext *, LArena *, LValue, LValue);
typedef struct LAllocation LAllocation;
struct LValue {
  LTag tag;
  LTag packed; /* L_UNIT for descriptors, otherwise the scalar lane type. */
  int64_t number;
  size_t length;
  union { LValue *items; int64_t *scalars; uint8_t *booleans; };
  size_t rank;
  LValue *shape;
  const char *record_name;
  const char *field_names;
  LHandler *handler;
  union { LArena *owner; LAllocation *lease; };
  LDispatch dispatch;
  LMFactory machine;
  void *continuation;
};
/* Each allocation belongs to one arena. A transfer moves its cleanup record. */
struct LAllocation {
  LAllocation *previous, **link;
  LArena *arena;
  void *items;
  bool combined;
  size_t bytes;
};
struct LArena { LAllocation *top; LArena *previous; LArena *next; bool active; };
struct LHandler {
  int64_t code;
  bool abortive;
  bool borrowed;
  LValue **references;
  LArena **owners;
  size_t count;
  LArena *destination;
  void *machine_delimiter;
};
#ifdef L_PROVIDER
extern LArena *l_active_arenas;
#else
LArena *l_active_arenas;
#endif
/* Control allocations are independent of lexical arenas and participate in
   fatal-error cleanup, including a failure while constructing a frame. */
typedef struct LControlAllocation LControlAllocation;
struct LControlAllocation { LControlAllocation *previous, *next; max_align_t alignment; };
#ifdef L_PROVIDER
extern LControlAllocation *l_control_allocations;
#else
LControlAllocation *l_control_allocations;
#endif
typedef struct LFile LFile;
struct LFile { FILE *handle; LFile *previous; };
#ifdef L_PROVIDER
extern LFile *l_active_files;
#else
LFile *l_active_files;
#endif
struct LContext {
  size_t steps, allocated, step_limit, element_limit, depth;
  const char *step_site;
  LHandler *pending;
  LValue payload;
};
typedef enum { OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_LT, OP_LE, OP_GT, OP_GE } LOp;

static void l_link(LArena *arena, LAllocation *entry) {
  entry->arena=arena;
  entry->link=&arena->top;
  entry->previous=arena->top;
  if(entry->previous) entry->previous->link=&entry->previous;
  arena->top=entry;
}
static void l_unlink(LAllocation *entry) {
  *entry->link=entry->previous;
  if(entry->previous) entry->previous->link=entry->link;
}
static void l_transfer(LArena *dst, LAllocation *entry) {
  l_unlink(entry);
  l_link(dst,entry);
}
static void l_release(LAllocation *entry) {
  l_unlink(entry);
  if(!entry->combined) free(entry->items);
  free(entry);
}
static void l_arena_clear(LArena *arena) {
  while(arena->top) l_release(arena->top);
  if (arena->active) {
    if (arena->next) arena->next->previous = arena->previous;
    else l_active_arenas = arena->previous;
    if (arena->previous) arena->previous->next = arena->next;
    arena->active = false;
  }
}
static void l_arena_open(LArena *arena) {
  arena->top = NULL;
  arena->previous = l_active_arenas;
  arena->next = NULL;
  arena->active = true;
  if (l_active_arenas) l_active_arenas->next = arena;
  l_active_arenas = arena;
}
// The process owns all arenas. A failure terminates without running user code.
static void l_fail(const char *message) {
  while (l_active_files) {
    fclose(l_active_files->handle);
    l_active_files=l_active_files->previous;
  }
  while (l_active_arenas) l_arena_clear(l_active_arenas);
  while (l_control_allocations) {
    LControlAllocation *entry=l_control_allocations;
    l_control_allocations=entry->previous;
    free(entry);
  }
  fprintf(stderr, "%s\n", message);
  exit(2);
}
static void l_tick(LContext *ctx) {
  if (ctx->steps == ctx->step_limit) {
    fprintf(stderr, "ResourceExhausted: step budget (limit %zu) at ", ctx->step_limit);
    l_fail(ctx->step_site ? ctx->step_site : "native entry");
  }
  ctx->steps++;
}
static void l_tick_at(LContext *ctx, const char *site) {
  ctx->step_site = site;
  l_tick(ctx);
}
/* A batch may cross only operations that cannot fail or change program state.
   The caller retains the original ticks when the budget is too small. */
static inline bool l_try_ticks(LContext *ctx, size_t count, const char *last_site) {
  if(ctx->steps>ctx->step_limit || count>ctx->step_limit-ctx->steps) return false;
  ctx->steps+=count;
  ctx->step_site=last_site;
  return true;
}
static void l_enter(LContext *ctx) {
  if (ctx->depth>=128) l_fail("ResourceExhausted: native call depth");
  ctx->depth++;
}
static void l_leave(LContext *ctx) { ctx->depth--; }
static LValue l_apply(LContext *ctx, LArena *dst, LValue closure, LValue arguments);
static LValue l_effect_apply(LContext *ctx, LArena *dst, LValue evidence, LValue request);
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
static bool l_is_array(LValue value) { return value.tag==L_VECTOR || value.tag==L_MATRIX; }
static size_t l_rank(LValue value) {
  if (!l_is_array(value)) l_fail("expected array");
  return value.tag==L_VECTOR ? 1 : value.rank;
}
static size_t l_axis(LValue value, size_t axis) {
  if(value.tag==L_RECORD && axis<value.rank) return (size_t)value.shape[axis].number;
  if (axis>=l_rank(value)) l_fail("ShapeMismatch");
  return value.tag==L_VECTOR ? value.length : (size_t)value.shape[axis].number;
}
static void l_check_rank(LValue value, size_t rank) {
  if (l_rank(value)!=rank) l_fail("ShapeMismatch");
}
static void l_check_axis(LValue value, size_t axis, int64_t expected) {
  if (expected<0 || l_axis(value,axis)!=(uint64_t)expected) l_fail("ShapeMismatch");
}
static bool l_same_shape(LValue a, LValue b) {
  if (l_rank(a)!=l_rank(b)) return false;
  for(size_t axis=0;axis<l_rank(a);axis++) if(l_axis(a,axis)!=l_axis(b,axis)) return false;
  return true;
}
static inline int64_t l_nat64(int64_t n) {
  if(n<0) l_fail("DomainError: negative Nat");
  return n;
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
static void l_charge(LContext *ctx,size_t n) {
  if(n>ctx->element_limit-ctx->allocated) l_fail("ResourceExhausted: element budget");
  ctx->allocated+=n;
}
static LAllocation *l_record_allocation(void) {
  LAllocation *entry=malloc(sizeof *entry);
  if(!entry) l_fail("ResourceExhausted: allocation record");
  return entry;
}
static size_t l_width(LTag packed) {
  return packed==L_BOOL ? sizeof(uint8_t) : packed ? sizeof(int64_t) : sizeof(LValue);
}
static LValue l_vector(LContext *ctx,LArena *arena,size_t n,bool charge,LTag packed) {
  /* Preserve the source size guard even if a compact representation fits. */
  if(n>SIZE_MAX/sizeof(LValue)) l_fail("ResourceExhausted: allocation size");
  if(charge) l_charge(ctx,n);
  LValue result={.tag=L_VECTOR,.length=n,.packed=packed};
  if(!n) return result;
  size_t bytes=n*l_width(packed);
  LAllocation *entry;
  /* Keep short descriptor lists and their cleanup record in one allocation. */
  if(!packed && n<=16) {
    _Static_assert(_Alignof(LAllocation)>=_Alignof(LValue),"descriptor alignment");
    entry=calloc(1,sizeof(*entry)+bytes);
    if(!entry) l_fail("ResourceExhausted: allocation");
    entry->combined=true;
    entry->items=entry+1;
  } else {
    entry=l_record_allocation();
    entry->combined=false;
    entry->items=calloc(n,l_width(packed));
    if(!entry->items) { free(entry); l_fail("ResourceExhausted: allocation"); }
  }
  entry->bytes=bytes;
  result.lease=entry;
  if(packed==L_BOOL) result.booleans=entry->items;
  else if(packed) result.scalars=entry->items;
  else result.items=entry->items;
  l_link(arena,entry);
  return result;
}
static LValue l_array(LContext *ctx, LArena *arena, size_t n, bool charge) {
  return l_vector(ctx,arena,n,charge,L_UNIT);
}
static LValue l_get(LValue x,size_t i) {
  if(i>=x.length) l_fail("BoundsError");
  if(x.packed==L_BOOL) return l_bool(x.booleans[i]);
  if(x.packed) return (LValue){.tag=x.packed,.number=x.scalars[i]};
  return x.items[i];
}
/* The caller iterates over this vector's own length. */
static inline int64_t l_lane_at(LValue x,size_t i) {
  if(x.packed==L_BOOL) return x.booleans[i];
  if(x.packed) return x.scalars[i];
  return x.items[i].number;
}
static void l_put(LValue x,size_t i,LValue v) {
  if(i>=x.length) l_fail("BoundsError");
  if(x.packed) {
    if(v.tag!=x.packed) l_fail("invalid scalar write");
    if(x.packed==L_BOOL) x.booleans[i]=(uint8_t)v.number;
    else x.scalars[i]=v.number;
  } else x.items[i]=v;
}
static void l_copy_span(LValue result,size_t base,LValue input,size_t lo,size_t hi) {
  if(hi<lo || hi>input.length || base>result.length || hi-lo>result.length-base) l_fail("BoundsError");
  if(hi==lo) return;
  if(result.packed && result.packed==input.packed) {
    if(result.packed==L_BOOL) memmove(result.booleans+base,input.booleans+lo,hi-lo);
    else memmove(result.scalars+base,input.scalars+lo,(hi-lo)*sizeof(int64_t));
  } else {
    for(size_t i=0;i<hi-lo;i++) l_put(result,base+i,l_get(input,lo+i));
  }
}
static LValue l_copy_depth(LContext *ctx, LArena *dst, LValue value, size_t depth, bool scoped) {
  if(depth>32) l_fail("ResourceExhausted: value nesting");
  if(value.tag==L_EFFECT && scoped) return value;
  /* Relocate the handle only. The unique frame remains with the delimiter
     or its owning store. The checker enforces single use of the handle. */
  if(value.tag==L_RESUMPTION) return value;
  if (value.tag==L_STORAGE || value.tag==L_EFFECT || value.tag==L_STORE || value.tag==L_REFERENCE) l_fail("resource permission cannot be copied");
  if (value.tag != L_VECTOR && value.tag != L_PRODUCT && value.tag!=L_STRING && value.tag!=L_MATRIX && value.tag!=L_CLOSURE && value.tag!=L_RECORD && value.tag!=L_SUM) return value;
  LValue result = l_vector(ctx,dst,value.length,false,value.packed);
  result.tag=value.tag; result.number=value.number;result.rank=value.rank;
  result.record_name=value.record_name;
  result.field_names=value.field_names;
  result.dispatch=value.dispatch;
  result.machine=value.machine;
  if(value.tag==L_MATRIX || (value.tag==L_RECORD && value.rank)) {
    LValue shape=l_array(ctx,dst,value.rank,false);
    for(size_t i=0;i<value.rank;i++) shape.items[i]=value.shape[i];
    result.rank=value.rank; result.shape=shape.items;
  }
  if(value.packed) {
    if(depth==32 && value.length) l_fail("ResourceExhausted: value nesting");
    l_copy_span(result,0,value,0,value.length);
    return result;
  }
  for (size_t i = 0; i < value.length; i++) {
    result.items[i] = l_copy_depth(ctx,dst,value.items[i],depth+1,scoped || value.tag==L_CLOSURE);
  }
  return result;
}
static LValue l_copy(LContext *ctx, LArena *dst, LValue value) {
  if(value.tag<=L_NAT) return value;
  return l_copy_depth(ctx,dst,value,0,false);
}
static bool l_full_vector(LArena *arena,LValue value) {
  if(value.tag!=L_VECTOR || !value.length || !value.lease || value.lease->arena!=arena) return false;
  if(value.packed==L_BOOL) return value.booleans==value.lease->items && value.length==value.lease->bytes;
  if(value.packed) return value.scalars==value.lease->items && value.length==value.lease->bytes/sizeof(int64_t);
  return value.items==value.lease->items && value.length==value.lease->bytes/sizeof(LValue);
}
/* Only the terminating scope can relinquish its cleanup record. */
static LValue l_finish(LContext *ctx,LArena *dst,LArena *src,LValue value) {
  if(value.packed && l_full_vector(src,value)) {
    l_transfer(dst,value.lease);
    return value;
  }
  return l_copy(ctx,dst,value);
}
/* Only private trees of vectors with scalar leaves use early release.
   Every escaping read has an independent copy, including repeated children. */
static void l_drop_vectors(LValue old) {
  if(old.tag!=L_VECTOR || !old.length) return;
  if(!old.packed) for(size_t i=0;i<old.length;i++) l_drop_vectors(old.items[i]);
  l_release(old.lease);
}
static LValue l_replace(LValue old,LValue next) {
  if(old.lease!=next.lease) l_drop_vectors(old);
  return next;
}
static LValue l_effect(LHandler *handler, size_t operations, LDispatch dispatch) {
  return (LValue){.tag=L_EFFECT,.handler=handler,.length=operations,.dispatch=dispatch};
}
static LValue l_effect_operation(LValue evidence, size_t operation) {
  if(evidence.tag!=L_EFFECT || operation>=evidence.length) l_fail("invalid effect operation");
  evidence.handler+=operation;
  evidence.length=1;
  return evidence;
}
static LHandler *l_effect_handler(LValue evidence) {
  if(evidence.tag!=L_EFFECT || !evidence.handler) l_fail("invalid effect evidence");
  return evidence.handler;
}
static int64_t l_effect_code(LValue evidence) {
  LHandler *handler=l_effect_handler(evidence);
  if(handler->abortive && !handler->machine_delimiter) l_fail("abortive effect cannot resume");
  return handler->code;
}
static LValue *l_effect_reference(LValue evidence,size_t index) {
  LHandler *handler=l_effect_handler(evidence);
  if(index>=handler->count)l_fail("invalid effect capture");
  return handler->references[index];
}
static LValue l_effect_capture(LValue evidence, size_t index) {
  LHandler *handler=l_effect_handler(evidence);
  if(index>=handler->count) l_fail("invalid effect capture");
  return *handler->references[index];
}
static LArena *l_effect_owner(LValue evidence, size_t index) {
  LHandler *handler=l_effect_handler(evidence);
  if(index>=handler->count || !handler->owners[index]) l_fail("invalid effect resource owner");
  return handler->owners[index];
}
static void l_effect_fail(LContext *ctx, LValue evidence, LValue payload) {
  LHandler *handler=l_effect_handler(evidence);
  if(!handler->abortive || ctx->pending) l_fail("invalid abortive effect");
  LValue saved=l_copy(ctx,handler->destination,payload);
  ctx->payload=saved;
  ctx->pending=handler;
}
static bool l_effect_pending(LContext *ctx) { return ctx->pending!=NULL; }
static bool l_effect_matches(LContext *ctx, LValue evidence) {
  return ctx->pending==l_effect_handler(evidence);
}
static LValue l_effect_take(LContext *ctx, LValue evidence) {
  if(!l_effect_pending(ctx) || !l_effect_matches(ctx,evidence)) l_fail("invalid effect target");
  LValue payload=ctx->payload;
  ctx->pending=NULL;
  ctx->payload=l_unit();
  return payload;
}
static LValue l_closure(LContext *ctx, LArena *arena, int64_t code, size_t arity, LValue captures, LDispatch dispatch) {
  captures.tag=L_CLOSURE;
  LValue result=l_copy(ctx,arena,captures);
  result.tag=L_CLOSURE;result.dispatch=dispatch;result.number=code;result.rank=arity;
  return result;
}
static LValue l_dispatch(LContext *ctx, LArena *dst, LValue target, LValue arguments) {
  if(!target.dispatch) l_fail("missing function or handler");
  return target.dispatch(ctx,dst,target,arguments);
}
static void l_check_call(LValue closure, LValue arguments) {
  if(closure.tag!=L_CLOSURE || arguments.tag!=L_VECTOR || closure.rank!=arguments.length)
    l_fail("invalid function application");
}
static LValue l_capture(LValue closure, size_t index) {
  if(closure.tag!=L_CLOSURE || index>=closure.length) l_fail("invalid closure capture");
  return closure.items[index];
}
static LValue l_product(LContext *ctx, LArena *arena, size_t count) {
  LValue result=l_array(ctx,arena,count,true);result.tag=L_PRODUCT;return result;
}
static LValue l_record(LContext *ctx, LArena *arena, const char *name, const char *fields, size_t count, bool opaque) {
  LValue result=l_array(ctx,arena,count,true);
  result.tag=L_RECORD;
  result.record_name=name;
  result.field_names=opaque ? NULL : fields;
  return result;
}
static LValue l_variant(LContext *ctx, LArena *arena, const char *type_name,
                       const char *constructor, int64_t tag, LValue payload, size_t count) {
  LValue result=l_array(ctx,arena,count,true);
  result.tag=L_SUM;
  result.number=tag;
  result.record_name=type_name;
  result.field_names=constructor;
  if (count) result.items[0]=payload;
  return result;
}
static int64_t l_variant_tag(LValue value, const char *type_name) {
  if (value.tag!=L_SUM || strcmp(value.record_name,type_name)!=0) l_fail("invalid sum type");
  return value.number;
}
static LValue l_project(LValue value, size_t index) {
  if ((value.tag!=L_PRODUCT && value.tag!=L_RECORD && value.tag!=L_SUM) || index>=value.length) l_fail("invalid aggregate projection");
  return value.items[index];
}
/* Compact paths keep dependent result guards independent of activation frames.
   pN. projects, a visits every element, sN. selects a sum. */
static void l_check_path(LContext *ctx,LValue value,const char *path,int axis,
                         int64_t expected,const char *nominal) {
  if(*path=='a') {
    for(size_t i=0;i<value.length;i++) {l_tick(ctx);l_check_path(ctx,l_get(value,i),path+1,axis,expected,nominal);}
    return;
  }
  if(*path=='p' || *path=='s') {
    char kind=*path++;size_t index=0;
    while(*path>='0' && *path<='9')index=index*10+(size_t)(*path++-'0');
    if(*path++!='.')l_fail("invalid result check path");
    if(kind=='s' && value.number!=(int64_t)index)return;
    if(kind=='p')value=l_project(value,index);
    l_check_path(ctx,value,path,axis,expected,nominal);return;
  }
  if(*path)l_fail("invalid result check path");
  if(axis==-4)l_fail("ShapeMismatch");
  else if(axis==-3)l_fail("value does not inhabit !");
  else if(axis==-2)(void)l_variant_tag(value,nominal);
  else if(axis==-1)l_check_rank(value,(size_t)expected);
  else l_check_axis(value,(size_t)axis,expected);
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
static bool l_file_close(LFile *file) {
  l_active_files=file->previous;
  return fclose(file->handle)==0;
}
typedef struct { bool ok; LValue value; } LIOResult;
static LIOResult l_read_file_operation(LContext *ctx, LArena *arena, LValue path_value) {
  char *path=l_path(ctx,arena,path_value);
  FILE *handle=fopen(path,"rb");
  if (!handle) return (LIOResult){false,l_unit()};
  LFile file={handle,l_active_files};l_active_files=&file;
  struct stat status;
  bool ok=false;
  LValue result=l_unit();
  if (fstat(fileno(handle),&status)!=0 || !S_ISREG(status.st_mode)) goto finished;
  if (fseek(handle,0,SEEK_END)!=0) goto finished;
  long size=ftell(handle);
  if (size<0 || fseek(handle,0,SEEK_SET)!=0) goto finished;
  result=l_vector(ctx,arena,(size_t)size,true,L_NAT);
  for (size_t i=0;i<result.length;i++) {
    int byte=fgetc(handle);
    if (byte==EOF) goto finished;
    l_put(result,i,l_number(L_NAT,byte));
  }
  ok=true;
finished:
  if (!l_file_close(&file)) ok=false;
  return (LIOResult){ok,ok ? result : l_unit()};
}
static LIOResult l_write_file_operation(LContext *ctx, LArena *arena, LValue path_value, LValue bytes) {
  char *path=l_path(ctx,arena,path_value);
  for (size_t i=0;i<bytes.length;i++) {
    LValue byte=l_get(bytes,i);
    if (byte.tag!=L_NAT || byte.number<0 || byte.number>255)
      l_fail("DomainError: byte outside 0..255");
  }
  FILE *handle=fopen(path,"wb");
  if (!handle) return (LIOResult){false,l_unit()};
  LFile file={handle,l_active_files};l_active_files=&file;
  bool ok=true;
  for (size_t i=0;i<bytes.length;i++) {
    if (fputc((int)l_get(bytes,i).number,handle)==EOF) { ok=false; break; }
  }
  if (!l_file_close(&file)) ok=false;
  return (LIOResult){ok,l_unit()};
}
static LValue l_io_outcome(LContext *ctx, LArena *arena, LIOResult outcome, bool recoverable) {
  if (!recoverable) {
    if (!outcome.ok) l_fail("IoError");
    return outcome.value;
  }
  LValue payload=outcome.ok ? outcome.value : l_string(ctx,arena,"IoError",7);
  return l_variant(ctx,arena,"Result",outcome.ok ? "Ok" : "Err",outcome.ok ? 0 : 1,payload,1);
}
static LValue l_read_file(LContext *ctx, LArena *arena, LValue path) {
  return l_io_outcome(ctx,arena,l_read_file_operation(ctx,arena,path),false);
}
static LValue l_write_file(LContext *ctx, LArena *arena, LValue path, LValue bytes) {
  return l_io_outcome(ctx,arena,l_write_file_operation(ctx,arena,path,bytes),false);
}
static LValue l_try_read_file(LContext *ctx, LArena *arena, LValue path) {
  return l_io_outcome(ctx,arena,l_read_file_operation(ctx,arena,path),true);
}
static LValue l_try_write_file(LContext *ctx, LArena *arena, LValue path, LValue bytes) {
  return l_io_outcome(ctx,arena,l_write_file_operation(ctx,arena,path,bytes),true);
}
static LValue l_snapshot(LContext *ctx, LArena *dst, LValue value) {
  LValue result=l_vector(ctx,dst,value.length,true,value.packed);
  l_copy_span(result,0,value,0,value.length);
  return result;
}
// A private descriptor stores capacity in length and initialized length in rank.
static LValue l_storage_new(LContext *ctx, LArena *owner, LValue capacity,LTag packed) {
  if(!packed) l_fail("invalid buffer element type");
  LValue result=l_array(ctx,owner,1,false);
  result.tag=L_STORAGE;
  result.owner=owner;
  result.items[0]=l_vector(ctx,owner,(size_t)capacity.number,true,packed);
  return result;
}
static LValue *l_storage_state(LValue buffer) {
  if (buffer.tag!=L_STORAGE || buffer.length!=1) l_fail("invalid buffer permission");
  LValue *state=&buffer.items[0];
  if (state->tag!=L_VECTOR || state->rank>state->length) l_fail("invalid buffer state");
  if (state->number) l_fail("BorrowConflict: buffer permission is suspended");
  return state;
}
static LArena *l_storage_owner(LValue buffer) {
  (void)l_storage_state(buffer);
  if(!buffer.owner) l_fail("invalid buffer owner");
  return buffer.owner;
}
static LValue l_view(LValue value,size_t lo,size_t hi) {
  if(lo>hi || hi>value.length) l_fail("BoundsError");
  LValue view={.tag=L_VECTOR,.packed=value.packed,.length=hi-lo};
  if(hi>lo) {
    if(value.packed==L_BOOL) {view.booleans=value.booleans+lo;view.lease=value.lease;}
    else if(value.packed) {view.scalars=value.scalars+lo;view.lease=value.lease;}
    else view.items=value.items+lo;
  }
  return view;
}
static LValue l_initialized(LValue handle) {
  LValue *a=l_storage_state(handle);
  return l_view(*a,0,a->rank);
}
static bool l_fits(LValue handle, LValue values) {
  LValue *a=l_storage_state(handle);
  return values.length<=a->length-a->rank;
}
static bool l_in_prefix(LValue handle, LValue length) {
  return length.number>=0 && (uint64_t)length.number<=l_storage_state(handle)->rank;
}
static LValue l_append_one(LValue handle,LValue item) {
  LValue *a=l_storage_state(handle);
  if(a->rank==a->length) return l_bool(false);
  l_put(*a,a->rank,item);
  a->rank++;
  return l_bool(true);
}
/* Only a function return from the declaring buffer's scope can consume it. */
static LValue l_finish_buffer(LContext *ctx,LArena *dst,LValue handle) {
  LValue *a=l_storage_state(handle);
  LValue prefix=l_initialized(handle);
  if(!prefix.length || prefix.length<a->length-prefix.length)
    return l_snapshot(ctx,dst,prefix);
  l_charge(ctx,prefix.length);
  l_transfer(dst,prefix.lease);
  *a=l_unit();
  return prefix;
}
static void l_initialize(LValue handle, LValue values) {
  LValue *a=l_storage_state(handle);
  if(!l_fits(handle,values)) l_fail("BoundsError");
  l_copy_span(*a,a->rank,values,0,values.length);
  a->rank+=values.length;
}
static void l_reallocate(LContext *ctx, LValue handle, LValue capacity) {
  LValue *a=l_storage_state(handle);
  if(capacity.number<0 || (uint64_t)capacity.number<a->rank) l_fail("BoundsError");
  LValue next=l_vector(ctx,l_storage_owner(handle),(size_t)capacity.number,true,a->packed);
  l_copy_span(next,0,*a,0,a->rank);
  next.rank=a->rank;
  LAllocation *old=a->lease;
  *a=next;
  if(old) l_release(old);
}
static void l_forget(LValue handle, LValue length) {
  if(!l_in_prefix(handle,length)) l_fail("BoundsError");
  l_storage_state(handle)->rank=(size_t)length.number;
}
static LValue l_storage_capacity(LValue buffer) {
  return l_number(L_NAT,(int64_t)l_storage_state(buffer)->length);
}
static void l_check_split(LValue value, int64_t cut) {
  if(cut<0 || (uint64_t)cut>value.length) l_fail("BoundsError");
}
static LValue l_storage_borrow(LValue buffer, int64_t cut) {
  LValue *state=l_storage_state(buffer);
  if(cut<0 || (uint64_t)cut>state->rank) l_fail("BoundsError");
  LValue view=l_initialized(buffer);
  state->number=1;
  return view;
}
static void l_storage_restore(LValue buffer) {
  if(buffer.tag!=L_STORAGE || buffer.length!=1 || !buffer.items[0].number)
    l_fail("invalid buffer borrow restoration");
  buffer.items[0].number=0;
}
static LValue l_fill(LValue view, LValue value) {
  for (size_t i=0;i<view.length;i++) l_put(view,i,value);
  return l_unit();
}
static LValue l_view_at(LValue view, LValue index) {
  if(index.number<0 || (uint64_t)index.number>=view.length) l_fail("BoundsError");
  return l_get(view,(size_t)index.number);
}
static LValue l_view_write(LValue view, LValue index, LValue value) {
  if(index.number<0 || (uint64_t)index.number>=view.length) l_fail("BoundsError");
  l_put(view,(size_t)index.number,value);
  return l_unit();
}
/* The element type is fixed by the checked slice. Retain the descriptor
   fallback for scalar vectors returned through generic code. */
static inline int64_t l_view_lane(LValue view,int64_t index,LTag element) {
  if(index<0 || (uint64_t)index>=view.length) l_fail("BoundsError");
  if(view.packed==element) {
    if(element==L_BOOL) return view.booleans[index];
    return view.scalars[index];
  }
  LValue value=l_get(view,(size_t)index);
  if(value.tag!=element) l_fail("invalid scalar read");
  return value.number;
}
static inline void l_view_store(LValue view,int64_t index,int64_t value,LTag element) {
  if(element==L_NAT) value=l_nat64(value);
  if(index<0 || (uint64_t)index>=view.length) l_fail("BoundsError");
  if(view.packed==element) {
    if(element==L_BOOL) view.booleans[index]=(uint8_t)value;
    else view.scalars[index]=value;
  } else l_put(view,(size_t)index,l_number(element,value));
}
static bool l_equal(LValue a, LValue b) {
  if (a.tag != b.tag) return false;
  if (a.tag != L_VECTOR && a.tag!=L_PRODUCT && a.tag!=L_STRING && a.tag!=L_MATRIX && a.tag!=L_RECORD && a.tag!=L_SUM) return a.number == b.number;
  if ((a.tag==L_RECORD || a.tag==L_SUM) && strcmp(a.record_name,b.record_name)!=0) return false;
  if (a.tag==L_SUM && a.number!=b.number) return false;
  if (a.tag==L_MATRIX && !l_same_shape(a,b)) return false;
  if (a.length != b.length) return false;
  for (size_t i = 0; i < a.length; i++) {
    if (!l_equal(l_get(a,i),l_get(b,i))) return false;
  }
  return true;
}
static inline int64_t l_add64(int64_t x,int64_t y) {
    int64_t z;
#if defined(__GNUC__) || defined(__clang__)
    if(__builtin_add_overflow(x,y,&z)) l_fail("Overflow");
#else
    if ((y > 0 && x > INT64_MAX-y) || (y < 0 && x < INT64_MIN-y)) l_fail("Overflow");
    z = x+y;
#endif
    return z;
}
static inline int64_t l_sub64(int64_t x,int64_t y) {
    int64_t z;
#if defined(__GNUC__) || defined(__clang__)
    if(__builtin_sub_overflow(x,y,&z)) l_fail("Overflow");
#else
    if ((y < 0 && x > INT64_MAX+y) || (y > 0 && x < INT64_MIN+y)) l_fail("Overflow");
    z = x-y;
#endif
    return z;
}
static inline int64_t l_mul64(int64_t x,int64_t y) {
    int64_t z;
#if defined(__GNUC__) || defined(__clang__)
    if(__builtin_mul_overflow(x,y,&z)) l_fail("Overflow");
#else
    if (x > 0) {
      if ((y > 0 && x > INT64_MAX/y) || (y < 0 && y < INT64_MIN/x)) l_fail("Overflow");
    } else if (x < 0) {
      if ((y > 0 && x < INT64_MIN/y) || (y < 0 && y < INT64_MAX/x)) l_fail("Overflow");
    }
    z = x*y;
#endif
    return z;
}
static inline int64_t l_div64(int64_t x,int64_t y) {
    int64_t z;
    if (!y) l_fail("DivisionByZero");
    if (x == INT64_MIN && y == -1) l_fail("Overflow");
    z = x/y;
    return z;
}
static inline LValue l_scalar(LOp op, LValue a, LValue b) {
  int64_t x = a.number, y = b.number, z = 0;
  if (a.tag != b.tag) l_fail("operand type mismatch");
  switch (op) {
  case OP_ADD: z=l_add64(x,y); break;
  case OP_SUB: z=l_sub64(x,y); break;
  case OP_MUL: z=l_mul64(x,y); break;
  case OP_DIV: z=l_div64(x,y); break;
  case OP_LT: return l_bool(x<y);
  case OP_LE: return l_bool(x<=y);
  case OP_GT: return l_bool(x>y);
  case OP_GE: return l_bool(x>=y);
  }
  return l_number(a.tag,z);
}
static LValue l_binary(LContext *ctx, LArena *arena, LOp op, LValue a, LValue b) {
  if (!l_is_array(a) && !l_is_array(b)) return l_scalar(op,a,b);
  LValue shape=l_is_array(a) ? a : b;
  size_t n=shape.length;
  if (l_is_array(a) && l_is_array(b) && !l_same_shape(a,b)) l_fail("ShapeMismatch");
  LValue result=l_vector(ctx,arena,n,true,op>=OP_LT ? L_BOOL : shape.packed);
  if(shape.tag==L_MATRIX) {result.tag=L_MATRIX;result.rank=shape.rank;result.shape=shape.shape;}
  for (size_t i=0; i<n; i++) l_put(result,i,l_scalar(op,
    l_is_array(a) ? l_get(a,i) : a, l_is_array(b) ? l_get(b,i) : b));
  return result;
}
static LValue l_negate(LContext *ctx, LArena *arena, LValue x) {
  if (l_is_array(x)) {
    LValue out=l_vector(ctx,arena,x.length,true,x.packed);
    if(x.tag==L_MATRIX) {out.tag=L_MATRIX;out.rank=x.rank;out.shape=x.shape;}
    for (size_t i=0;i<x.length;i++) l_put(out,i,l_scalar(OP_SUB,l_number(l_get(x,i).tag,0),l_get(x,i)));
    return out;
  }
  return l_scalar(OP_SUB,l_number(x.tag,0),x);
}
static LValue l_index_one(LValue x, LValue index) {
  if (index.number < 0 || (uint64_t)index.number >= x.length) l_fail("BoundsError");
  return l_get(x,(size_t)index.number);
}
static LValue l_index(LContext *ctx, LArena *arena, LValue x, LValue index) {
  if(x.tag==L_MATRIX) {
    if(x.rank==0 && index.tag==L_UNIT) return l_get(x,0);
    if(index.tag!=L_PRODUCT || index.length!=x.rank) l_fail("BoundsError");
    size_t offset=0;
    for(size_t axis=0;axis<x.rank;axis++) {
      int64_t coordinate=index.items[axis].number;
      size_t extent=l_axis(x,axis);
      if(coordinate<0 || (uint64_t)coordinate>=extent) l_fail("BoundsError");
      // The shape product was checked by the constructor before publication.
      offset=offset*extent+(size_t)coordinate;
    }
    return l_get(x,offset);
  }
  if (!l_is_array(index)) return l_index_one(x,index);
  LValue result=l_vector(ctx,arena,index.length,true,x.packed);
  result.tag=index.tag;result.rank=index.rank;result.shape=index.shape;
  for (size_t i=0;i<index.length;i++) l_put(result,i,l_index_one(x,l_get(index,i)));
  return result;
}
static LValue l_shape(LContext *ctx, LArena *arena, LValue value) {
  size_t rank=l_rank(value);
  LValue result=l_vector(ctx,arena,rank,true,L_NAT);
  for(size_t axis=0;axis<rank;axis++) l_put(result,axis,l_number(L_NAT,(int64_t)l_axis(value,axis)));
  return result;
}
static size_t l_shape_size(LValue shape) {
  bool zero=false;
  for(size_t axis=0;axis<shape.length;axis++) {
    LValue size=l_get(shape,axis);
    if(size.tag!=L_NAT || size.number<0) l_fail("ShapeMismatch");
    if((uint64_t)size.number>(uint64_t)(INTPTR_MAX/2))
      l_fail("ResourceExhausted: size is not representable");
    if(size.number==0) zero=true;
  }
  if(zero) return 0;
  size_t size=1;
  for(size_t axis=0;axis<shape.length;axis++) {
    uint64_t extent=(uint64_t)l_get(shape,axis).number;
    if(extent>SIZE_MAX || (size_t)extent>SIZE_MAX/size) l_fail("ResourceExhausted: shape product");
    size*=(size_t)extent;
    if(size>(size_t)(INTPTR_MAX/2)) l_fail("ResourceExhausted: size is not representable");
  }
  return size;
}
static LValue l_rank_frame(LContext *ctx, LArena *arena, LValue value, size_t cell_rank) {
  if (!l_is_array(value)) {
    if (cell_rank) l_fail("ShapeMismatch");
    return l_array(ctx,arena,0,false);
  }
  size_t rank=l_rank(value);
  if (cell_rank>rank) l_fail("ShapeMismatch");
  LValue frame=l_array(ctx,arena,rank-cell_rank,false);
  for(size_t axis=0;axis<frame.length;axis++) frame.items[axis]=l_number(L_NAT,(int64_t)l_axis(value,axis));
  return frame;
}
static LValue l_rank_merge_frame(LValue left, LValue right) {
  if (!left.length) return right;
  if (!right.length) return left;
  if (left.length!=right.length) l_fail("ShapeMismatch");
  for(size_t axis=0;axis<left.length;axis++)
    if(left.items[axis].number!=right.items[axis].number) l_fail("ShapeMismatch");
  return left;
}
static void l_rank_check_axis(LValue value, size_t cell_rank, size_t axis, int64_t expected) {
  size_t rank=l_rank(value);
  if (cell_rank>rank || axis>=cell_rank) l_fail("ShapeMismatch");
  l_check_axis(value,rank-cell_rank+axis,expected);
}
static LValue l_rank_cell(LContext *ctx, LArena *arena, LValue value,
                          size_t cell_rank, LValue frame, size_t index) {
  if (!frame.length) index=0;
  if (!l_is_array(value)) return value;
  if (!cell_rank) {
    if(index>=value.length) l_fail("BoundsError");
    return l_get(value,index);
  }
  size_t rank=l_rank(value);
  LValue shape=l_array(ctx,arena,cell_rank,false);
  for(size_t axis=0;axis<cell_rank;axis++) shape.items[axis]=l_number(L_NAT,(int64_t)l_axis(value,rank-cell_rank+axis));
  size_t size=l_shape_size(shape);
  if(size && index>=value.length/size) l_fail("BoundsError");
  LValue cell=l_view(value,index*size,index*size+size);
  if(cell_rank!=1) {cell.tag=L_MATRIX;cell.rank=cell_rank;cell.shape=shape.items;}
  return cell;
}
static LValue l_rank_result(LContext *ctx, LArena *arena, LValue frame, LValue cell_shape, bool scalar,LTag packed) {
  if (!frame.length && scalar) return l_unit();
  LValue shape=l_array(ctx,arena,frame.length+cell_shape.length,false);
  for(size_t i=0;i<frame.length;i++) shape.items[i]=frame.items[i];
  for(size_t i=0;i<cell_shape.length;i++) shape.items[frame.length+i]=cell_shape.items[i];
  LValue result=l_vector(ctx,arena,l_shape_size(shape),true,packed);
  if(shape.length!=1) {result.tag=L_MATRIX;result.rank=shape.length;result.shape=shape.items;}
  return result;
}
static LValue l_rank_store(LContext *ctx, LArena *arena, LValue output, LValue frame,
                           LValue cell_shape, bool scalar, size_t index, LValue result) {
  if (!scalar) {
    l_check_rank(result,cell_shape.length);
    for(size_t axis=0;axis<cell_shape.length;axis++) l_check_axis(result,axis,l_get(cell_shape,axis).number);
  }
  if (!frame.length && scalar) return l_copy(ctx,arena,result);
  size_t size=scalar ? 1 : result.length;
  if(size && (size>output.length || index>=output.length/size)) l_fail("BoundsError");
  for(size_t i=0;i<size;i++) l_put(output,index*size+i,l_copy(ctx,arena,scalar ? result : l_get(result,i)));
  return output;
}
static size_t l_update_offset(LValue values, LValue index) {
  if (values.tag==L_VECTOR) {
    if (index.number<0 || (uint64_t)index.number>=values.length) l_fail("BoundsError");
    return (size_t)index.number;
  }
  if (values.rank==0 && index.tag==L_UNIT) return 0;
  if (index.tag!=L_PRODUCT || index.length!=values.rank) l_fail("BoundsError");
  size_t offset=0;
  for (size_t axis=0;axis<values.rank;axis++) {
    int64_t coordinate=index.items[axis].number;
    size_t extent=l_axis(values,axis);
    if (coordinate<0 || (uint64_t)coordinate>=extent) l_fail("BoundsError");
    offset=offset*extent+(size_t)coordinate;
  }
  return offset;
}
/* Only a final, exclusive use can request reuse. Preserve all checks and
   logical charges before changing the first lane. */
static LValue l_overlay_impl(LContext *ctx,LArena *arena,LValue values,LValue indices,
                             LValue replacements,bool batch,bool consume) {
  if(batch && !l_same_shape(indices,replacements)) l_fail("ShapeMismatch");
  size_t count=batch ? indices.length : 1;
  for(size_t i=0;i<count;i++) {
    if(batch) l_tick(ctx);
    (void)l_update_offset(values,batch ? l_get(indices,i) : indices);
  }
  for(size_t i=0;i<count;i++) for(size_t j=0;j<i;j++) {
    l_tick(ctx);
    if(l_update_offset(values,l_get(indices,i))==l_update_offset(values,l_get(indices,j)))
      l_fail("DomainError: duplicate scatter index");
  }
  LValue result;
  if(consume && !batch && l_full_vector(arena,values)) {
    l_charge(ctx,values.length);
    result=values;
  } else {
    result=l_snapshot(ctx,arena,values);
    result.tag=values.tag;result.rank=values.rank;result.shape=values.shape;
  }
  for(size_t i=0;i<count;i++)
    l_put(result,l_update_offset(values,batch ? l_get(indices,i) : indices),
          batch ? l_get(replacements,i) : replacements);
  /* A fallback snapshot of descriptors can still point into the old tree. */
  if(consume && !result.packed && result.lease!=values.lease) return l_copy(ctx,arena,result);
  return result;
}
static LValue l_overlay(LContext *ctx,LArena *arena,LValue values,LValue indices,
                        LValue replacements,bool batch) {
  return l_overlay_impl(ctx,arena,values,indices,replacements,batch,false);
}
typedef struct LReference LReference;
struct LReference {
  LValue *root;
  LArena *owner;
  LReference *parent;
  LValue coordinate;
  bool field, writable;
};
static LReference *l_reference_descriptor(LValue value) {
  if(value.tag!=L_REFERENCE || !value.continuation) l_fail("invalid reference");
  return value.continuation;
}
static LValue l_reference_get_at(LReference *ref,size_t depth) {
  if(depth>32) l_fail("ResourceExhausted: reference nesting");
  if(!ref->parent) return *ref->root;
  LValue parent=l_reference_get_at(ref->parent,depth+1);
  if(ref->field) {
    if(ref->coordinate.number<0 || (uint64_t)ref->coordinate.number>=parent.length)
      l_fail("BoundsError");
    return l_get(parent,(size_t)ref->coordinate.number);
  }
  return l_get(parent,l_update_offset(parent,ref->coordinate));
}
static LValue l_reference_get(LValue ref) {
  return l_reference_get_at(l_reference_descriptor(ref),0);
}
static LValue l_reference_allocate(LContext *ctx,LArena *arena,LReference ref) {
  size_t count=(sizeof(LReference)+sizeof(LValue)-1)/sizeof(LValue);
  LValue storage=l_array(ctx,arena,count,false);
  LReference *result=(LReference*)storage.items;
  *result=ref;
  return (LValue){.tag=L_REFERENCE,.continuation=result};
}
static LValue l_reference_new(LContext *ctx,LArena *arena,LValue *root,LArena *owner,bool writable) {
  if(writable) {
    LValue copy=l_copy(ctx,owner,*root);
    *root=copy;
  }
  return l_reference_allocate(ctx,arena,(LReference){.root=root,.owner=owner,.writable=writable});
}
static LValue l_reference_focus(LContext *ctx,LArena *arena,LValue source,LValue path,bool writable) {
  LReference *parent=l_reference_descriptor(source);
  if(writable && !parent->writable) l_fail("write through read-only reference");
  LValue result=l_reference_allocate(ctx,arena,(LReference){.parent=parent,.owner=parent->owner,
    .coordinate=l_number(L_NAT,0),.field=false,.writable=writable});
  /* An empty path aliases the same location without an extra projection. */
  LReference *alias=l_reference_descriptor(result);
  *alias=*parent;alias->writable=writable;
  for(size_t i=0;i<path.length;i++) {
    LValue step=l_get(path,i);
    LReference next={.parent=l_reference_descriptor(result),.owner=parent->owner,
      .field=l_truth(l_get(step,0)),.coordinate=l_copy(ctx,arena,l_get(step,1)),.writable=writable};
    result=l_reference_allocate(ctx,arena,next);
    (void)l_reference_get(result);
  }
  return result;
}
static void l_reference_set(LContext *ctx,LValue reference,LValue value) {
  LReference *ref=l_reference_descriptor(reference);
  if(!ref->writable) l_fail("write through read-only reference");
  LValue current=l_reference_get(reference);
  if(l_is_array(current) && (!l_is_array(value) || !l_same_shape(current,value))) l_fail("ShapeMismatch");
  LValue copy=l_copy(ctx,ref->owner,value);
  if(!ref->parent) {*ref->root=copy;return;}
  LValue parent=l_reference_get_at(ref->parent,0);
  size_t index=ref->field ? (size_t)ref->coordinate.number : l_update_offset(parent,ref->coordinate);
  l_put(parent,index,copy);
}
static void l_machine_reference(void) {}
static void l_machine_cell_argument(LValue value) {(void)value;}
/* Matrix shape metadata always consists of descriptors. */
static LValue *l_dimensions(LContext *ctx,LArena *arena,LValue shape) {
  if(!shape.packed) return shape.items;
  LValue result=l_array(ctx,arena,shape.length,false);
  l_copy_span(result,0,shape,0,shape.length);
  return result.items;
}
static LValue l_tabulate_array(LContext *ctx, LArena *arena, LValue shape,LTag packed) {
  LValue result=l_vector(ctx,arena,l_shape_size(shape),true,packed);
  if (shape.length!=1) {result.tag=L_MATRIX;result.rank=shape.length;result.shape=l_dimensions(ctx,arena,shape);}
  return result;
}
static LValue l_tabulate_index(LContext *ctx, LArena *arena, LValue shape, size_t index) {
  if (shape.length==0) return l_unit();
  if (shape.length==1) return l_number(L_NAT,(int64_t)index);
  LValue result=l_product(ctx,arena,shape.length);
  for (size_t axis=shape.length;axis>0;axis--) {
    size_t extent=(size_t)l_get(shape,axis-1).number;
    result.items[axis-1]=l_number(L_NAT,(int64_t)(index%extent));
    index/=extent;
  }
  return result;
}
/* Keep descriptor temporaries out of the caller's checked frame. */
static __attribute__((noinline)) LValue l_reshape(LContext *ctx, LArena *arena, LValue shape, LValue values) {
  bool zero=false;
  for(size_t axis=0;axis<shape.length;axis++) {
    LValue size=l_get(shape,axis);
    if(size.tag!=L_NAT || size.number<0) l_fail("ShapeMismatch");
    if((uint64_t)size.number>(uint64_t)(INTPTR_MAX/2))
      l_fail("ResourceExhausted: size is not representable");
    if(size.number==0) zero=true;
  }
  size_t size=zero ? 0 : 1;
  // Compare against the existing element count before multiplying. An
  // impossible shape is a domain error even if its exact product is huge.
  if(!zero) for(size_t axis=0;axis<shape.length;axis++) {
    uint64_t extent=(uint64_t)l_get(shape,axis).number;
    if(extent>values.length || size>values.length/(size_t)extent) l_fail("ShapeMismatch");
    size*=(size_t)extent;
  }
  if(size!=values.length) l_fail("ShapeMismatch");
  LValue result=l_vector(ctx,arena,size,true,values.packed);
  l_copy_span(result,0,values,0,size);
  if(shape.length!=1) {result.tag=L_MATRIX;result.rank=shape.length;result.shape=l_dimensions(ctx,arena,shape);}
  return result;
}
static __attribute__((noinline)) LValue l_reindex(LContext *ctx, LArena *arena, LValue order, LValue values) {
  size_t rank=l_rank(values);
  if(rank==1 && (order.tag==L_UNIT || (order.length==1 && l_get(order,0).number==0))) {
    LValue result=l_vector(ctx,arena,values.length,true,values.packed);
    for(size_t index=0;index<values.length;index++) l_tick(ctx);
    l_copy_span(result,0,values,0,values.length);
    return result;
  }
  if (order.tag==L_UNIT) {
    order=l_array(ctx,arena,rank,false);
    for(size_t axis=0;axis<rank;axis++) order.items[axis]=l_number(L_NAT,(int64_t)(rank-1-axis));
  }
  if(order.length!=rank) l_fail("ShapeMismatch");
  LValue seen=l_array(ctx,arena,rank,false);
  LValue shape=l_array(ctx,arena,rank,false);
  LValue coordinates=l_array(ctx,arena,rank,false);
  for(size_t axis=0;axis<rank;axis++) {
    int64_t source=l_get(order,axis).number;
    if(source<0 || (uint64_t)source>=rank || seen.items[(size_t)source].number) l_fail("ShapeMismatch");
    seen.items[(size_t)source].number=1;
    shape.items[axis]=l_number(L_NAT,(int64_t)l_axis(values,(size_t)source));
  }
  LValue result=l_vector(ctx,arena,values.length,true,values.packed);
  for(size_t index=0;index<values.length;index++) {
    l_tick(ctx);
    size_t remaining=index;
    for(size_t axis=rank;axis>0;axis--) {
      size_t extent=(size_t)l_get(shape,axis-1).number;
      coordinates.items[(size_t)l_get(order,axis-1).number].number=(int64_t)(remaining%extent);
      remaining/=extent;
    }
    size_t source=0;
    for(size_t axis=0;axis<rank;axis++) source=source*l_axis(values,axis)+(size_t)coordinates.items[axis].number;
    l_put(result,index,l_get(values,source));
  }
  if(rank!=1) {result.tag=L_MATRIX;result.rank=rank;result.shape=shape.items;}
  return result;
}
static inline size_t l_extent(int64_t n) {
  if(n<0) l_fail("ShapeMismatch");
  if((uint64_t)n>(uint64_t)(INTPTR_MAX/2)) l_fail("ResourceExhausted: size is not representable");
  return (size_t)n;
}
static inline int64_t l_range_at(size_t n,int64_t i) {
  if(i<0 || (uint64_t)i>=n) l_fail("BoundsError");
  return i;
}
static inline int64_t l_checked_lane(LValue xs,int64_t i) {
  return l_lane_at(xs,(size_t)l_range_at(xs.length,i));
}
static inline int64_t l_coordinate(size_t i) { return (int64_t)i; }
static size_t l_iota_extent(LContext *ctx,LValue n) {
  if(n.tag!=L_NAT || n.number<0) l_fail("DomainError: negative Nat");
  size_t size=(size_t)n.number;
  if(size>SIZE_MAX/sizeof(LValue)) l_fail("ResourceExhausted: allocation size");
  l_charge(ctx,size);
  if(ctx->steps>ctx->step_limit || size>ctx->step_limit-ctx->steps) {
    ctx->steps=ctx->step_limit;
    l_tick(ctx);
  }
  ctx->steps+=size;
  return size;
}
static size_t l_mask_count(LValue mask,LValue xs) {
  if (mask.length != xs.length) l_fail("ShapeMismatch");
  size_t count=0;
  if(mask.packed==L_BOOL) {
    for(size_t i=0;i<mask.length;i++) count+=mask.booleans[i];
  } else for (size_t i=0;i<mask.length;i++) if (l_truth(l_get(mask,i))) count++;
  return count;
}
static size_t l_selected_count(LContext *ctx,LValue mask,LValue xs) {
  size_t count=l_mask_count(mask,xs);
  l_charge(ctx,count);
  return count;
}
static inline int64_t l_selected_lane(LValue mask,LValue xs,size_t *cursor,bool reverse) {
  while(reverse ? *cursor>0 : *cursor<xs.length) {
    size_t i=reverse ? --*cursor : (*cursor)++;
    if(l_lane_at(mask,i)) return l_lane_at(xs,i);
  }
  l_fail("BoundsError");
  return 0;
}
static LValue l_compress(LContext *ctx, LArena *arena, LValue mask, LValue xs) {
  size_t count=l_mask_count(mask,xs);
  LValue result=l_vector(ctx,arena,count,true,xs.packed);
  size_t j=0;
  if(mask.packed==L_BOOL && (xs.packed==L_I64 || xs.packed==L_NAT)) {
    for(size_t i=0;i<mask.length;i++) if(mask.booleans[i]) result.scalars[j++]=xs.scalars[i];
  } else for (size_t i=0;i<mask.length;i++) if (l_truth(l_get(mask,i))) l_put(result,j++,l_get(xs,i));
  return result;
}
static LValue l_span(LContext *ctx, LArena *arena, LValue xs, size_t lo, size_t hi) {
  if (lo>hi || hi>xs.length) l_fail("BoundsError");
  LValue result=l_vector(ctx,arena,hi-lo,true,xs.packed);
  l_copy_span(result,0,xs,lo,hi);
  return result;
}
// Two full spans also occur in the tail builder. Charge the combined
// allocation once, even if one or both operands are empty.
static LValue l_concat(LContext *ctx, LArena *arena, LValue a, LValue b) {
  if (a.length>SIZE_MAX-b.length) l_fail("ResourceExhausted: concat size");
  LValue result=l_vector(ctx,arena,a.length+b.length,true,a.packed ? a.packed : b.packed);
  l_copy_span(result,0,a,0,a.length);
  l_copy_span(result,a.length,b,0,b.length);
  return result;
}
static void l_print(LValue v) {
  switch(v.tag) {
  case L_REFERENCE: l_fail("a reference cannot be published"); break;
  case L_STORAGE: l_fail("buffer permission cannot be published"); break;
  case L_CLOSURE: fputs("<function>",stdout);break;
  case L_STORE: case L_RESUMPTION: case L_EFFECT: l_fail("effect permission cannot be printed");break;
  case L_UNIT: fputs("()",stdout); break;
  case L_BOOL: fputs(v.number ? "true" : "false",stdout); break;
  case L_I64: case L_NAT: printf("%lld",(long long)v.number); break;
  case L_VECTOR:
    putchar('[');
    for (size_t i=0;i<v.length;i++) { if(i) putchar(','); l_print(l_get(v,i)); }
    putchar(']'); break;
  case L_PRODUCT:
    putchar('(');
    for (size_t i=0;i<v.length;i++) {if(i)putchar(',');l_print(l_get(v,i));}
    putchar(')');break;
  case L_RECORD: {
    fputs(v.record_name,stdout);
    if (!v.field_names) { fputs("{...}",stdout); break; }
    putchar('{');
    const char *field=v.field_names;
    for (size_t i=0;i<v.length;i++) {
      if (i) putchar(',');
      while (*field && *field!=',') putchar(*field++);
      if (*field==',') field++;
      putchar('=');
      l_print(l_get(v,i));
    }
    putchar('}');
    break;
  }
  case L_SUM:
    if (!v.field_names) {
      fputs(v.record_name,stdout);
      fputs("{...}",stdout);
      break;
    }
    fputs(v.field_names,stdout);
    if (v.length) {
      putchar('(');
      l_print(v.items[0]);
      putchar(')');
    }
    break;
  case L_MATRIX:
    fputs("reshape([",stdout);
    for(size_t axis=0;axis<v.rank;axis++) {if(axis)putchar(',');printf("%lld",(long long)v.shape[axis].number);}
    fputs("],[",stdout);
    for(size_t i=0;i<v.length;i++) {if(i)putchar(',');l_print(l_get(v,i));}
    fputs("])",stdout);break;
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
