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

typedef enum { L_UNIT, L_BOOL, L_I64, L_NAT, L_VECTOR, L_PRODUCT, L_RESULT, L_STRING, L_MATRIX, L_BUFFER, L_CLOSURE, L_RECORD, L_SUM, L_EFFECT } LTag;
typedef struct LHandler LHandler;
typedef struct LArena LArena;
typedef struct LValue LValue;
typedef struct LContext LContext;
typedef struct LMFrame LMFrame;
typedef LMFrame *(*LMFactory)(LContext *,LArena *,LMFrame *,LValue *,LValue *,size_t);
typedef LValue (*LDispatch)(LContext *, LArena *, LValue, LValue);
struct LValue {
  LTag tag;
  int64_t number;
  size_t length;
  LValue *items;
  size_t rank;
  LValue *shape;
  const char *record_name;
  const char *field_names;
  LHandler *handler;
  LArena *owner;
  LDispatch dispatch;
  LMFactory machine;
  void *continuation;
};
typedef struct LAllocation LAllocation;
struct LAllocation { LAllocation *previous; LValue *items; size_t count; };
struct LArena { LAllocation *top; LArena *previous; LArena *next; bool active; };
struct LHandler {
  int64_t code;
  bool abortive;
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
typedef enum { OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_LT, OP_LE, OP_GT, OP_GE,
  OP_EQ, OP_MAX, OP_MIN, OP_AND, OP_OR } LOp;

static void l_arena_clear(LArena *arena) {
  while (arena->top) {
    LAllocation *entry = arena->top;
    arena->top = entry->previous;
    free(entry->items);
    free(entry);
  }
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
static LValue l_number(LTag tag, int64_t n) {
  if (tag == L_NAT && n < 0) l_fail("DomainError: negative Nat");
  return (LValue){ .tag = tag, .number = n };
}
static LValue l_bool(bool b) { return (LValue){ .tag = L_BOOL, .number = b }; }
static LValue l_ancestor(LContext *ctx, LValue parent, LValue start, LValue last, bool reachable) {
  if (start.number<0 || (uint64_t)start.number>=parent.length || last.number<0 ||
      (reachable && (uint64_t)last.number>=parent.length)) l_fail("BoundsError");
  for (size_t i=0;i<parent.length;i++) {
    l_tick(ctx);
    if (parent.items[i].number<0 || (uint64_t)parent.items[i].number>=parent.length)
      l_fail("BoundsError");
  }
  size_t current=(size_t)start.number;
  uint64_t remaining=reachable ? parent.length : (uint64_t)last.number;
  for (;;) {
    l_tick(ctx);
    if (reachable && current==(uint64_t)last.number) return l_bool(true);
    if (!remaining) return reachable ? l_bool(false) : l_number(L_NAT,(int64_t)current);
    current=(size_t)parent.items[current].number;
    remaining--;
  }
}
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
  entry->count=n;
  entry->previous = arena->top;
  arena->top = entry;
  result.items = entry->items;
  return result;
}
static LValue l_copy_depth(LContext *ctx, LArena *dst, LValue value, size_t depth, bool scoped) {
  if(depth>32) l_fail("ResourceExhausted: value nesting");
  if(value.tag==L_EFFECT && scoped) return value;
  if (value.tag==L_BUFFER || value.tag==L_EFFECT) l_fail("resource permission cannot be copied");
  if (value.tag != L_VECTOR && value.tag != L_PRODUCT && value.tag != L_RESULT && value.tag!=L_STRING && value.tag!=L_MATRIX && value.tag!=L_CLOSURE && value.tag!=L_RECORD && value.tag!=L_SUM) return value;
  LValue result = l_array(ctx, dst, value.length, false);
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
  for (size_t i = 0; i < value.length; i++) {
    result.items[i] = l_copy_depth(ctx,dst,value.items[i],depth+1,scoped || value.tag==L_CLOSURE);
  }
  return result;
}
static LValue l_copy(LContext *ctx, LArena *dst, LValue value) {
  return l_copy_depth(ctx,dst,value,0,false);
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
static LValue l_result(LContext *ctx, LArena *arena, bool ok, LValue payload) {
  LValue result=l_array(ctx,arena,1,true);result.tag=L_RESULT;result.number=ok;result.items[0]=payload;return result;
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
  if ((value.tag!=L_PRODUCT && value.tag!=L_RESULT && value.tag!=L_RECORD && value.tag!=L_SUM) || index>=value.length) l_fail("invalid aggregate projection");
  return value.items[index];
}
/* Compact paths keep dependent result guards independent of activation frames.
   pN. projects, a visits every element, o/e selects Result, sN. selects a sum. */
static void l_check_path(LContext *ctx,LValue value,const char *path,int axis,
                         int64_t expected,const char *nominal) {
  if(*path=='a') {
    for(size_t i=0;i<value.length;i++) {l_tick(ctx);l_check_path(ctx,value.items[i],path+1,axis,expected,nominal);}
    return;
  }
  if(*path=='o' || *path=='e') {
    if((value.number!=0)!=(*path=='o'))return;
    l_check_path(ctx,value,path+1,axis,expected,nominal);return;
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
  result=l_array(ctx,arena,(size_t)size,true);
  for (size_t i=0;i<result.length;i++) {
    int byte=fgetc(handle);
    if (byte==EOF) goto finished;
    result.items[i]=l_number(L_NAT,byte);
  }
  ok=true;
finished:
  if (!l_file_close(&file)) ok=false;
  return (LIOResult){ok,ok ? result : l_unit()};
}
static LIOResult l_write_file_operation(LContext *ctx, LArena *arena, LValue path_value, LValue bytes) {
  char *path=l_path(ctx,arena,path_value);
  for (size_t i=0;i<bytes.length;i++) {
    if (bytes.items[i].tag!=L_NAT || bytes.items[i].number<0 || bytes.items[i].number>255)
      l_fail("DomainError: byte outside 0..255");
  }
  FILE *handle=fopen(path,"wb");
  if (!handle) return (LIOResult){false,l_unit()};
  LFile file={handle,l_active_files};l_active_files=&file;
  bool ok=true;
  for (size_t i=0;i<bytes.length;i++) {
    if (fputc((int)bytes.items[i].number,handle)==EOF) { ok=false; break; }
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
  return l_result(ctx,arena,outcome.ok,payload);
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
  LValue result=l_array(ctx,dst,value.length,true);
  for (size_t i=0;i<value.length;i++) result.items[i]=value.items[i];
  return result;
}
// A private descriptor stores capacity in length and initialized length in rank.
static LValue l_buffer_new(LContext *ctx, LArena *owner, LValue capacity) {
  LValue result=l_array(ctx,owner,1,false);
  result.tag=L_BUFFER;
  result.owner=owner;
  result.items[0]=l_array(ctx,owner,(size_t)capacity.number,true);
  return result;
}
static LValue *l_buffer_state(LValue buffer) {
  if (buffer.tag!=L_BUFFER || buffer.length!=1) l_fail("invalid buffer permission");
  LValue *state=&buffer.items[0];
  if (state->tag!=L_VECTOR || state->rank>state->length) l_fail("invalid buffer state");
  if (state->number) l_fail("BorrowConflict: buffer permission is suspended");
  return state;
}
static LArena *l_buffer_owner(LValue buffer) {
  (void)l_buffer_state(buffer);
  if(!buffer.owner) l_fail("invalid buffer owner");
  return buffer.owner;
}
static LValue l_buffer_append(LValue buffer, LValue values) {
  LValue *state=l_buffer_state(buffer);
  if (values.length>state->length-state->rank) return l_bool(false);
  for (size_t i=0;i<values.length;i++) state->items[state->rank+i]=values.items[i];
  state->rank+=values.length;
  return l_bool(true);
}
static LValue l_buffer_reserve(LContext *ctx, LArena *owner, LValue buffer, LValue capacity) {
  LValue *state=l_buffer_state(buffer);
  if ((uint64_t)capacity.number>state->length) {
    LValue replacement=l_array(ctx,owner,(size_t)capacity.number,true);
    for (size_t i=0;i<state->rank;i++) replacement.items[i]=state->items[i];
    replacement.rank=state->rank;
    *state=replacement;
  }
  return l_unit();
}
static LValue l_buffer_length(LValue buffer) {
  return l_number(L_NAT,(int64_t)l_buffer_state(buffer)->rank);
}
static LValue l_buffer_truncate(LValue buffer, LValue length) {
  LValue *state=l_buffer_state(buffer);
  if(length.number<0 || (uint64_t)length.number>state->rank) l_fail("BoundsError");
  state->rank=(size_t)length.number;
  return l_unit();
}
static LValue l_buffer_capacity(LValue buffer) {
  return l_number(L_NAT,(int64_t)l_buffer_state(buffer)->length);
}
static void l_check_split(LValue value, int64_t cut) {
  if(cut<0 || (uint64_t)cut>value.length) l_fail("BoundsError");
}
static LValue l_buffer_borrow(LValue buffer, int64_t cut) {
  LValue *state=l_buffer_state(buffer);
  if(cut<0 || (uint64_t)cut>state->rank) l_fail("BoundsError");
  LValue view={.tag=L_VECTOR,.length=state->rank,.items=state->rank ? state->items : NULL};
  state->number=1;
  return view;
}
static LValue l_buffer_view(LValue buffer) { return l_buffer_borrow(buffer,0); }
static void l_buffer_restore(LValue buffer) {
  if(buffer.tag!=L_BUFFER || buffer.length!=1 || !buffer.items[0].number)
    l_fail("invalid buffer borrow restoration");
  buffer.items[0].number=0;
}
static LValue l_buffer_values(LContext *ctx, LArena *dst, LValue buffer) {
  LValue *state=l_buffer_state(buffer);
  LValue result=l_array(ctx,dst,state->rank,true);
  for (size_t i=0;i<state->rank;i++) result.items[i]=state->items[i];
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
static LValue l_view_at(LValue view, LValue index) {
  if(index.number<0 || (uint64_t)index.number>=view.length) l_fail("BoundsError");
  return view.items[(size_t)index.number];
}
static LValue l_view_write(LValue view, LValue index, LValue value) {
  if(index.number<0 || (uint64_t)index.number>=view.length) l_fail("BoundsError");
  view.items[(size_t)index.number]=value;
  return l_unit();
}
static bool l_equal(LValue a, LValue b) {
  if (a.tag != b.tag) return false;
  if (a.tag != L_VECTOR && a.tag!=L_PRODUCT && a.tag!=L_RESULT && a.tag!=L_STRING && a.tag!=L_MATRIX && a.tag!=L_RECORD && a.tag!=L_SUM) return a.number == b.number;
  if ((a.tag==L_RECORD || a.tag==L_SUM) && strcmp(a.record_name,b.record_name)!=0) return false;
  if (a.tag==L_SUM && a.number!=b.number) return false;
  if (a.tag==L_MATRIX && !l_same_shape(a,b)) return false;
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
  if (!l_is_array(a) && !l_is_array(b)) return l_scalar(op,a,b);
  LValue shape=l_is_array(a) ? a : b;
  size_t n=shape.length;
  if (l_is_array(a) && l_is_array(b) && !l_same_shape(a,b)) l_fail("ShapeMismatch");
  LValue result = l_array(ctx,arena,n,true);
  if(shape.tag==L_MATRIX) {result.tag=L_MATRIX;result.rank=shape.rank;result.shape=shape.shape;}
  for (size_t i=0; i<n; i++) result.items[i] = l_scalar(op,
    l_is_array(a) ? a.items[i] : a, l_is_array(b) ? b.items[i] : b);
  return result;
}
static LValue l_negate(LContext *ctx, LArena *arena, LValue x) {
  if (l_is_array(x)) {
    LValue out=l_array(ctx,arena,x.length,true);
    if(x.tag==L_MATRIX) {out.tag=L_MATRIX;out.rank=x.rank;out.shape=x.shape;}
    for (size_t i=0;i<x.length;i++) out.items[i]=l_scalar(OP_SUB,l_number(x.items[i].tag,0),x.items[i]);
    return out;
  }
  return l_scalar(OP_SUB,l_number(x.tag,0),x);
}
static LValue l_bool_not(LContext *ctx, LArena *arena, LValue value) {
  if(!l_is_array(value)) return l_bool(!l_truth(value));
  LValue result=l_array(ctx,arena,value.length,true);
  if(value.tag==L_MATRIX) {result.tag=L_MATRIX;result.rank=value.rank;result.shape=value.shape;}
  for(size_t i=0;i<value.length;i++) result.items[i]=l_bool(!l_truth(value.items[i]));
  return result;
}
static LValue l_index_one(LValue x, LValue index) {
  if (index.number < 0 || (uint64_t)index.number >= x.length) l_fail("BoundsError");
  return x.items[(size_t)index.number];
}
static LValue l_index(LContext *ctx, LArena *arena, LValue x, LValue index) {
  if(x.tag==L_MATRIX) {
    if(x.rank==0 && index.tag==L_UNIT) return x.items[0];
    if(index.tag!=L_PRODUCT || index.length!=x.rank) l_fail("BoundsError");
    size_t offset=0;
    for(size_t axis=0;axis<x.rank;axis++) {
      int64_t coordinate=index.items[axis].number;
      size_t extent=l_axis(x,axis);
      if(coordinate<0 || (uint64_t)coordinate>=extent) l_fail("BoundsError");
      // The shape product was checked by the constructor before publication.
      offset=offset*extent+(size_t)coordinate;
    }
    return x.items[offset];
  }
  if (!l_is_array(index)) return l_index_one(x,index);
  LValue result=l_array(ctx,arena,index.length,true);
  result.tag=index.tag;result.rank=index.rank;result.shape=index.shape;
  for (size_t i=0;i<index.length;i++) result.items[i]=l_index_one(x,index.items[i]);
  return result;
}
static LValue l_reduce(LOp op, LValue seed, LValue xs) {
  for (size_t i=xs.length;i>0;i--) seed=l_scalar(op,xs.items[i-1],seed);
  return seed;
}
static LValue l_shape(LContext *ctx, LArena *arena, LValue value) {
  size_t rank=l_rank(value);
  LValue result=l_array(ctx,arena,rank,true);
  for(size_t axis=0;axis<rank;axis++) result.items[axis]=l_number(L_NAT,(int64_t)l_axis(value,axis));
  return result;
}
static size_t l_shape_size(LValue shape) {
  bool zero=false;
  for(size_t axis=0;axis<shape.length;axis++) {
    if(shape.items[axis].tag!=L_NAT || shape.items[axis].number<0) l_fail("ShapeMismatch");
    if((uint64_t)shape.items[axis].number>(uint64_t)(INTPTR_MAX/2))
      l_fail("ResourceExhausted: size is not representable");
    if(shape.items[axis].number==0) zero=true;
  }
  if(zero) return 0;
  size_t size=1;
  for(size_t axis=0;axis<shape.length;axis++) {
    uint64_t extent=(uint64_t)shape.items[axis].number;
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
    return value.items[index];
  }
  size_t rank=l_rank(value);
  LValue shape=l_array(ctx,arena,cell_rank,false);
  for(size_t axis=0;axis<cell_rank;axis++) shape.items[axis]=l_number(L_NAT,(int64_t)l_axis(value,rank-cell_rank+axis));
  size_t size=l_shape_size(shape);
  if(size && index>=value.length/size) l_fail("BoundsError");
  LValue cell={.tag=L_VECTOR,.length=size,.items=size ? value.items+index*size : NULL};
  if(cell_rank!=1) {cell.tag=L_MATRIX;cell.rank=cell_rank;cell.shape=shape.items;}
  return cell;
}
static LValue l_rank_result(LContext *ctx, LArena *arena, LValue frame, LValue cell_shape, bool scalar) {
  if (!frame.length && scalar) return l_unit();
  LValue shape=l_array(ctx,arena,frame.length+cell_shape.length,false);
  for(size_t i=0;i<frame.length;i++) shape.items[i]=frame.items[i];
  for(size_t i=0;i<cell_shape.length;i++) shape.items[frame.length+i]=cell_shape.items[i];
  LValue result=l_array(ctx,arena,l_shape_size(shape),true);
  if(shape.length!=1) {result.tag=L_MATRIX;result.rank=shape.length;result.shape=shape.items;}
  return result;
}
static LValue l_rank_store(LContext *ctx, LArena *arena, LValue output, LValue frame,
                           LValue cell_shape, bool scalar, size_t index, LValue result) {
  if (!scalar) {
    l_check_rank(result,cell_shape.length);
    for(size_t axis=0;axis<cell_shape.length;axis++) l_check_axis(result,axis,cell_shape.items[axis].number);
  }
  if (!frame.length && scalar) return l_copy(ctx,arena,result);
  size_t size=scalar ? 1 : result.length;
  if(size && (size>output.length || index>=output.length/size)) l_fail("BoundsError");
  for(size_t i=0;i<size;i++) output.items[index*size+i]=l_copy(ctx,arena,scalar ? result : result.items[i]);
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
static LValue l_update(LContext *ctx, LArena *arena, LValue values, LValue index, LValue replacement) {
  size_t offset=l_update_offset(values,index);
  LValue result=l_array(ctx,arena,values.length,true);
  for (size_t i=0;i<values.length;i++) result.items[i]=values.items[i];
  result.tag=values.tag;result.rank=values.rank;result.shape=values.shape;
  result.items[offset]=replacement;
  return result;
}
static LValue l_scatter(LContext *ctx, LArena *arena, LValue values, LValue indices, LValue replacements) {
  if (!l_same_shape(indices,replacements)) l_fail("ShapeMismatch");
  for (size_t i=0;i<indices.length;i++) {
    l_tick(ctx);
    (void)l_update_offset(values,indices.items[i]);
  }
  for (size_t i=0;i<indices.length;i++) for (size_t j=0;j<i;j++) {
    l_tick(ctx);
    if (l_update_offset(values,indices.items[i])==l_update_offset(values,indices.items[j]))
      l_fail("DomainError: duplicate scatter index");
  }
  LValue result=l_array(ctx,arena,values.length,true);
  for (size_t i=0;i<values.length;i++) result.items[i]=values.items[i];
  result.tag=values.tag;
  result.rank=values.rank;
  result.shape=values.shape;
  for (size_t i=0;i<indices.length;i++) result.items[l_update_offset(values,indices.items[i])]=replacements.items[i];
  return result;
}
static LValue l_select(LContext *ctx, LArena *arena, LValue mask, LValue yes, LValue no) {
  LValue values[3]={mask,yes,no};
  const LValue *shape=NULL;
  for (size_t i=0;i<3;i++) if (l_is_array(values[i])) {
    if (shape && !l_same_shape(*shape,values[i])) l_fail("ShapeMismatch");
    shape=&values[i];
  }
  if (!shape) return l_truth(mask) ? yes : no;
  LValue result=l_array(ctx,arena,shape->length,true);
  result.tag=shape->tag;result.rank=shape->rank;result.shape=shape->shape;
  for (size_t i=0;i<result.length;i++) {
    LValue condition=l_is_array(mask) ? mask.items[i] : mask;
    LValue selected=l_truth(condition) ? yes : no;
    result.items[i]=l_is_array(selected) ? selected.items[i] : selected;
  }
  return result;
}
static LValue l_tabulate_array(LContext *ctx, LArena *arena, LValue shape) {
  LValue result=l_array(ctx,arena,l_shape_size(shape),true);
  if (shape.length!=1) {result.tag=L_MATRIX;result.rank=shape.length;result.shape=shape.items;}
  return result;
}
static LValue l_tabulate_index(LContext *ctx, LArena *arena, LValue shape, size_t index) {
  if (shape.length==0) return l_unit();
  if (shape.length==1) return l_number(L_NAT,(int64_t)index);
  LValue result=l_product(ctx,arena,shape.length);
  for (size_t axis=shape.length;axis>0;axis--) {
    size_t extent=(size_t)shape.items[axis-1].number;
    result.items[axis-1]=l_number(L_NAT,(int64_t)(index%extent));
    index/=extent;
  }
  return result;
}
static LValue l_reshape(LContext *ctx, LArena *arena, LValue shape, LValue values) {
  bool zero=false;
  for(size_t axis=0;axis<shape.length;axis++) {
    if(shape.items[axis].tag!=L_NAT || shape.items[axis].number<0) l_fail("ShapeMismatch");
    if((uint64_t)shape.items[axis].number>(uint64_t)(INTPTR_MAX/2))
      l_fail("ResourceExhausted: size is not representable");
    if(shape.items[axis].number==0) zero=true;
  }
  size_t size=zero ? 0 : 1;
  // Compare against the existing element count before multiplying. An
  // impossible shape is a domain error even if its exact product is huge.
  if(!zero) for(size_t axis=0;axis<shape.length;axis++) {
    uint64_t extent=(uint64_t)shape.items[axis].number;
    if(extent>values.length || size>values.length/(size_t)extent) l_fail("ShapeMismatch");
    size*=(size_t)extent;
  }
  if(size!=values.length) l_fail("ShapeMismatch");
  LValue result=l_array(ctx,arena,size,true);
  for(size_t i=0;i<size;i++) result.items[i]=values.items[i];
  if(shape.length!=1) {result.tag=L_MATRIX;result.rank=shape.length;result.shape=shape.items;}
  return result;
}
static LValue l_sums(LContext *ctx, LArena *arena, LValue values, LTag scalar) {
  LValue result=l_array(ctx,arena,values.length,true);
  for(size_t end=0;end<values.length;end++) {
    LValue sum=l_number(scalar,0);
    for(size_t i=end+1;i>0;i--) {l_tick(ctx);sum=l_scalar(OP_ADD,values.items[i-1],sum);}
    result.items[end]=sum;
  }
  return result;
}
static LValue l_permute_axes(LContext *ctx, LArena *arena, LValue order, LValue values) {
  size_t rank=l_rank(values);
  if(order.length!=rank) l_fail("ShapeMismatch");
  LValue seen=l_array(ctx,arena,rank,false);
  LValue shape=l_array(ctx,arena,rank,false);
  LValue coordinates=l_array(ctx,arena,rank,false);
  for(size_t axis=0;axis<rank;axis++) {
    int64_t source=order.items[axis].number;
    if(source<0 || (uint64_t)source>=rank || seen.items[(size_t)source].number) l_fail("ShapeMismatch");
    seen.items[(size_t)source].number=1;
    shape.items[axis]=l_number(L_NAT,(int64_t)l_axis(values,(size_t)source));
  }
  LValue result=l_array(ctx,arena,values.length,true);
  for(size_t index=0;index<values.length;index++) {
    l_tick(ctx);
    size_t remaining=index;
    for(size_t axis=rank;axis>0;axis--) {
      size_t extent=(size_t)shape.items[axis-1].number;
      coordinates.items[(size_t)order.items[axis-1].number].number=(int64_t)(remaining%extent);
      remaining/=extent;
    }
    size_t source=0;
    for(size_t axis=0;axis<rank;axis++) source=source*l_axis(values,axis)+(size_t)coordinates.items[axis].number;
    result.items[index]=values.items[source];
  }
  if(rank!=1) {result.tag=L_MATRIX;result.rank=rank;result.shape=shape.items;}
  return result;
}
static LValue l_transpose(LContext *ctx, LArena *arena, LValue values) {
  size_t rank=l_rank(values);
  LValue order=l_array(ctx,arena,rank,false);
  for(size_t axis=0;axis<rank;axis++) order.items[axis]=l_number(L_NAT,(int64_t)(rank-1-axis));
  return l_permute_axes(ctx,arena,order,values);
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
  case L_BUFFER: l_fail("buffer permission cannot be published"); break;
  case L_CLOSURE: fputs("<function>",stdout);break;
  case L_EFFECT: l_fail("effect permission cannot be printed");break;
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
      l_print(v.items[i]);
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
  case L_RESULT:
    fputs(v.number ? "Ok(" : "Err(",stdout);l_print(v.items[0]);putchar(')');break;
  case L_MATRIX:
    fputs("reshape([",stdout);
    for(size_t axis=0;axis<v.rank;axis++) {if(axis)putchar(',');printf("%lld",(long long)v.shape[axis].number);}
    fputs("],[",stdout);
    for(size_t i=0;i<v.length;i++) {if(i)putchar(',');l_print(v.items[i]);}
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
