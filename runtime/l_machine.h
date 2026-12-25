/* Explicit one-shot control stack. Generated code never uses the C stack for
   an L call, request, or resumption. Suspended frames own their cleanup lists. */
typedef struct LMContinuation LMContinuation;
typedef struct LMCleanup LMCleanup;
typedef struct LMDelimiter LMDelimiter;
typedef struct LMBuild LMBuild;
typedef struct LMGuard LMGuard;
struct LMBuild { LMBuild *next; LArena arena; LValue prefix; bool suffix, aggregate, deferred; size_t hole; LMGuard *guards; };
struct LMGuard { LMGuard *next; int axis; int64_t expected; bool conflict; const char *path,*nominal; };
typedef struct LMItem LMItem;
typedef struct LMStore LMStore;
struct LMItem { LValue value; LMItem *next; LArena owned; };
struct LMStore { LMItem *first, *last; size_t length; LMContinuation *detached; LMStore *children, *next; };
struct LMCleanup {
  LMStore *store;
  LMCleanup *previous;
  LArena *arena;
  LMDelimiter *delimiter;
  LValue buffer;
};
struct LMFrame {
  LMFrame *caller, *older, *newer;
  LArena *dst;
  LValue *result;
  LMCleanup *cleanups;
  LArena inputs;
  LMBuild *builds;
  LMGuard *guards;
  LMContinuation *continuation;
  LMContinuation *clause;
  int code, pc;
  bool references;
  LMFrame *(*step)(LContext *,LMFrame *);
  void (*relocate)(LContext *,LMFrame *,LMFrame *);
};
struct LMDelimiter {
  LMFrame *owner;
  LValue *result;
  int exit_pc;
  LArena *destination;
  LMCleanup *cleanups;
  LMCleanup *outer_cleanups;
  LMContinuation *boundary;
};
struct LMContinuation {
  /* A clause owns its request and temporary answer until it returns.
     The delimiter can survive any number of such calls. */
  LArena clause_arena;
  LMStore *target, *store;
  LValue pending;
  LMContinuation *next;
  bool consumed;
  LMFrame *captured;
  int owner_pc;
  LValue *response;
  LArena *response_arena;
  LMDelimiter *delimiter;
  LMContinuation *previous_boundary;
  LMFrame *resumer;
  LValue *resumer_result;
};
#ifdef L_PROVIDER
extern LMFrame *lm_frames;
#else
LMFrame *lm_frames;
#endif
static LValue lm_effect(LHandler *handler,size_t count,LDispatch dispatch,LMFactory machine) {
  LValue value=l_effect(handler,count,dispatch);value.machine=machine;return value;
}
static LValue lm_closure(LContext *ctx,LArena *dst,int64_t code,size_t arity,
                         LValue captures,LDispatch dispatch,LMFactory machine) {
  LValue value=l_closure(ctx,dst,code,arity,captures,dispatch);value.machine=machine;return value;
}
static void *lm_allocate(size_t bytes) {
  if(bytes>SIZE_MAX-sizeof(LControlAllocation)) l_fail("ResourceExhausted: allocation");
  LControlAllocation *entry=calloc(1,sizeof(*entry)+bytes);
  if(!entry) l_fail("ResourceExhausted: allocation");
  entry->previous=l_control_allocations;
  if(l_control_allocations) l_control_allocations->next=entry;
  l_control_allocations=entry;
  return entry+1;
}
static void lm_release(void *p) {
  LControlAllocation *entry=(LControlAllocation *)p-1;
  if(entry->next) entry->next->previous=entry->previous;
  else l_control_allocations=entry->previous;
  if(entry->previous) entry->previous->next=entry->next;
  free(entry);
}

static void lm_release_continuation(LMContinuation *k) {
  if(k->clause_arena.active) l_arena_clear(&k->clause_arena);
  lm_release(k);
}
static void lm_track_arena(LMFrame *f, LArena *arena) {
  LMCleanup *c=lm_allocate(sizeof(*c));
  c->previous=f->cleanups;c->arena=arena;f->cleanups=c;
}
static void lm_track_buffer(LMFrame *f, LValue buffer) {
  LMCleanup *c=lm_allocate(sizeof(*c));
  c->previous=f->cleanups;c->buffer=buffer;f->cleanups=c;
}
static void lm_untrack(LMFrame *f, LArena *arena, LValue buffer) {
  LMCleanup **p=&f->cleanups;
  while(*p) {
    LMCleanup *c=*p;
    if((arena && c->arena==arena) || (!arena && !c->arena && !c->delimiter && !c->store && c->buffer.items==buffer.items)) {
      *p=c->previous;lm_release(c);return;
    }
    p=&c->previous;
  }
  l_fail("invalid continuation cleanup");
}
static void lm_discard(LMFrame *,LMFrame *);
static void lm_destroy_store(LMStore *);
static void lm_drop_delimiter(LMDelimiter *d) {
  for(;;) {
    LMFrame *owned=NULL;
    for(LMFrame *f=lm_frames;f;f=f->older)
      if(f->clause && f->clause->delimiter==d) {owned=f;break;}
    if(!owned) return;
    lm_discard(owned,d->owner);
  }
}
static void lm_cleanup_to(LMFrame *f, LMCleanup *limit) {
  while(f->cleanups!=limit) {
    LMCleanup *c=f->cleanups;
    if(!c) l_fail("invalid continuation cleanup boundary");
    f->cleanups=c->previous;
    if(c->arena) { if(c->arena->active) l_arena_clear(c->arena); }
    else if(c->delimiter) lm_drop_delimiter(c->delimiter);
    else if(c->store) lm_destroy_store(c->store);
    else l_storage_restore(c->buffer);
    lm_release(c);
  }
}
static void lm_free_guards(LMGuard *g) {
  while(g) {LMGuard *next=g->next;lm_release(g);g=next;}
}
static void lm_free(LMFrame *f) {
  for(;;) {
    LMFrame *child=NULL;
    for(LMFrame *p=lm_frames;p;p=p->older) if(p->caller==f) {child=p;break;}
    if(!child) break;
    lm_discard(child,f);
  }
  lm_cleanup_to(f,NULL);
  lm_free_guards(f->guards);
  while(f->builds) {
    LMBuild *b=f->builds;f->builds=b->next;l_arena_clear(&b->arena);lm_free_guards(b->guards);lm_release(b);
  }
  if(f->newer) f->newer->older=f->older;else lm_frames=f->older;
  if(f->older) f->older->newer=f->newer;
  lm_release(f);
}
static void lm_discard(LMFrame *top, LMFrame *boundary) {
  while(top!=boundary) {
    if(!top) l_fail("invalid continuation delimiter");
    LMFrame *next=top->caller;
    /* A discarded handler clause owns its suspended continuation as well. */
    if(top->clause) {
      LMContinuation *k=top->clause;
      if(!k->consumed) lm_discard(k->captured,k->delimiter->owner);
      lm_release_continuation(k);top->clause=NULL;
    }
    lm_free(top);top=next;
  }
}
static void lm_tail_guard(LMFrame *f,const char *path,int axis,int64_t expected,const char *nominal) {
  for(LMGuard *g=f->guards;g;g=g->next) if(g->axis==axis && strcmp(g->path,path)==0 && ((g->nominal==NULL && nominal==NULL) || (g->nominal && nominal && strcmp(g->nominal,nominal)==0))) {
    g->conflict=g->conflict || g->expected!=expected;return;
  }
  LMGuard *g=lm_allocate(sizeof(*g));g->axis=axis;g->expected=expected;g->path=path;g->nominal=nominal;
  g->next=f->guards;f->guards=g;
}
static void lm_check_guards(LContext *ctx,LMFrame *f,LValue value) {
  for(LMGuard *g=f->guards;g;g=g->next) {
    l_check_path(ctx,value,g->path,g->conflict?-4:g->axis,g->expected,g->nominal);
  }
}
static bool lm_can_tail(LMFrame *f) {
  if(f->references) return false;
  for(LMCleanup *c=f->cleanups;c;c=c->previous) if(c->delimiter || c->store) return false;
  return true;
}
static LValue lm_relocate_slice(LMFrame *next,LMFrame *old,LValue value) {
  if(value.packed) {
    if(value.length) {
      for(LMCleanup *c=old->cleanups;c;c=c->previous)
        if(c->arena==value.lease->arena) {
          l_transfer(&next->inputs,value.lease);
          break;
        }
    }
    return value;
  }
  if(!value.items)return value;
  uintptr_t address=(uintptr_t)value.items;
  for(LMCleanup *c=old->cleanups;c;c=c->previous)if(c->arena) {
    LAllocation **link=&c->arena->top;
    while(*link) {
      LAllocation *entry=*link;uintptr_t start=(uintptr_t)entry->items;
      if(address>=start && address-start<entry->bytes) {
        l_transfer(&next->inputs,entry);return value;
      }
      link=&entry->previous;
    }
  }
  return value;
}
static LValue lm_relocate_value(LContext *ctx,LMFrame *next,LMFrame *old,LValue value) {
  if(value.tag==L_EFFECT || value.tag==L_STORE || value.tag==L_RESUMPTION || value.tag==L_REFERENCE) return value;
  if(value.tag!=L_STORAGE) return l_copy(ctx,&next->inputs,value);
  for(LMCleanup *c=old->cleanups;c;c=c->previous) {
    if(c->arena && c->arena==value.owner) {
      while(c->arena->top) {
        l_transfer(&next->inputs,c->arena->top);
      }
      value.owner=&next->inputs;
      break;
    }
  }
  return value;
}
static LMFrame *lm_tailcall(LMFactory factory,LContext *ctx,LMFrame *f,LArena *ordinary_dst,
                            LValue *ordinary_result,LValue *args,size_t count) {
  /* Delimiters retain their installation. Borrow cleanups are independent
     records and transfer with the return destination and owned storage. */
  if(!lm_can_tail(f)) return factory(ctx,ordinary_dst,f,ordinary_result,args,count);
  LMFrame *next=factory(ctx,f->dst,f->caller,f->result,args,count);
  next->continuation=f->continuation;next->clause=f->clause;f->clause=NULL;
  next->builds=f->builds;f->builds=NULL;
  next->guards=f->guards;f->guards=NULL;
  l_arena_open(&next->inputs);lm_track_arena(next,&next->inputs);
  next->relocate(ctx,next,f);
  LMCleanup *retained=NULL,**last=&retained;
  LMCleanup **link=&f->cleanups;
  while(*link) {
    LMCleanup *c=*link;
    if(!c->arena) {
      *link=c->previous;c->buffer=lm_relocate_value(ctx,next,f,c->buffer);
      *last=c;last=&c->previous;
    } else link=&c->previous;
  }
  *last=next->cleanups;next->cleanups=retained;
  lm_free(f);
  return next;
}
static LMBuild *lm_prepare_build(LMFrame *f) {
  LMBuild *b=lm_allocate(sizeof(*b));l_arena_open(&b->arena);
  b->guards=f->guards;f->guards=NULL;b->next=f->builds;f->builds=b;
  return b;
}
static void lm_prepare_concat(LContext *ctx,LMFrame *f,LValue prefix,bool suffix) {
  LMBuild *b=lm_prepare_build(f);
  b->suffix=suffix;b->prefix=l_copy(ctx,&b->arena,prefix);
}
static LMBuild *lm_prepare_aggregate(LContext *ctx,LMFrame *f,size_t count,size_t hole) {
  LMBuild *b=lm_prepare_build(f);
  b->aggregate=true;b->hole=hole;b->prefix=l_array(ctx,&b->arena,count,false);
  return b;
}
static LMBuild *lm_prepare_deferred_concat(LContext *ctx,LMFrame *f,size_t count,bool suffix) {
  LMBuild *b=lm_prepare_build(f);
  b->deferred=true;b->suffix=suffix;b->prefix=l_array(ctx,&b->arena,count,false);
  return b;
}
static void lm_charge_prefix(LContext *ctx,LMBuild *b) {
  if(b->deferred) {
    if(b->prefix.length>ctx->element_limit-ctx->allocated)l_fail("ResourceExhausted: element budget");
    ctx->allocated+=b->prefix.length;
  }
}
static void lm_prepare_shape(LContext *ctx,LMBuild *b,size_t index,const char *path,size_t axis) {
  if(!b->prefix.shape)b->prefix.shape=l_array(ctx,&b->arena,b->prefix.rank,false).items;
  b->prefix.shape[index]=(LValue){.field_names=path,.number=(int64_t)axis};
}
static LValue lm_shape_witness(LValue value,const char *path) {
  while(*path) {
    if(*path++!='p')l_fail("invalid shape witness path");
    size_t index=0;
    while(*path>='0' && *path<='9')index=index*10+(size_t)(*path++-'0');
    if(*path++!='.')l_fail("invalid shape witness path");
    value=l_project(value,index);
  }
  return value;
}
static LValue lm_build(LContext *ctx,LMFrame *f,LValue value) {
again:
  if(!f->builds) return value;
  if(f->builds->aggregate) {
    LMBuild *b=f->builds;
    LValue out=l_array(ctx,f->dst,b->prefix.length,true);
    LValue *items=out.items;out=b->prefix;out.items=items;
    for(size_t i=0;i<out.length;i++) out.items[i]=l_copy(ctx,f->dst,i==b->hole?value:b->prefix.items[i]);
    if(b->aggregate && out.tag==L_RECORD && out.rank) {
      out.shape=l_array(ctx,f->dst,out.rank,false).items;
      for(size_t i=0;i<out.rank;i++) {
        LValue recipe=b->prefix.shape[i];
        out.shape[i]=l_number(L_NAT,(int64_t)l_axis(lm_shape_witness(out,recipe.field_names),(size_t)recipe.number));
      }
    }
    LMFrame stage={.guards=b->guards};lm_check_guards(ctx,&stage,out);
    f->builds=b->next;l_arena_clear(&b->arena);lm_free_guards(b->guards);lm_release(b);
    value=out;goto again;
  }
  bool complex=false;
  for(LMBuild *b=f->builds;b && !b->aggregate;b=b->next)
    for(LMGuard *g=b->guards;g;g=g->next)if(*g->path)complex=true;
  if(complex) {
    LMBuild *b=f->builds;
    lm_charge_prefix(ctx,b);
    LValue out=b->suffix?l_concat(ctx,f->dst,value,b->prefix):l_concat(ctx,f->dst,b->prefix,value);
    LMFrame stage={.guards=b->guards};lm_check_guards(ctx,&stage,out);
    f->builds=b->next;l_arena_clear(&b->arena);lm_free_guards(b->guards);lm_release(b);
    value=out;goto again;
  }
  size_t total=value.length;
  LMBuild *stop=f->builds;
  while(stop && !stop->aggregate)stop=stop->next;
  for(LMBuild *b=f->builds;b!=stop;b=b->next) {
    lm_charge_prefix(ctx,b);
    if(b->prefix.length>SIZE_MAX-total) l_fail("ResourceExhausted: concat size");
    total+=b->prefix.length;
    /* Preserve the source allocation budget and inner-to-outer failure order. */
    if(total>ctx->element_limit-ctx->allocated) l_fail("ResourceExhausted: element budget");
    ctx->allocated+=total;
    LValue shape={.tag=L_VECTOR,.length=total};
    LMFrame stage={.guards=b->guards};lm_check_guards(ctx,&stage,shape);
  }
  LValue out=l_array(ctx,f->dst,total,false);
  size_t offset=0;
  for(LMBuild *b=f->builds;b!=stop;b=b->next) if(!b->suffix) offset+=b->prefix.length;
  size_t end=offset+value.length;
  for(size_t i=0;i<value.length;i++) out.items[offset+i]=l_copy(ctx,f->dst,l_get(value,i));
  while(f->builds!=stop) {
    LMBuild *b=f->builds;f->builds=b->next;
    size_t destination;
    if(b->suffix) {destination=end;end+=b->prefix.length;}
    else {offset-=b->prefix.length;destination=offset;}
    for(size_t i=0;i<b->prefix.length;i++) out.items[destination+i]=l_copy(ctx,f->dst,l_get(b->prefix,i));
    l_arena_clear(&b->arena);lm_free_guards(b->guards);lm_release(b);
  }
  value=out;goto again;
}
static LMFrame *lm_deliver(LContext *ctx, LMDelimiter *d, LValue value, LMContinuation *boundary) {
  if(boundary) {
    d->boundary=boundary->previous_boundary;
    *boundary->resumer_result=l_copy(ctx,boundary->resumer->dst,value);
    return boundary->resumer;
  }
  *d->result=l_copy(ctx,d->destination,value);
  lm_cleanup_to(d->owner,d->outer_cleanups);
  d->owner->pc=d->exit_pc;
  return d->owner;
}
/* The store retains cleanup responsibility for all detached frames.
   Their handles can change position inside aggregates and closures. */
static LValue lm_open_store(LMFrame *f) {
  LMCleanup *c=lm_allocate(sizeof(*c));
  c->store=lm_allocate(sizeof(LMStore));c->previous=f->cleanups;f->cleanups=c;
  return (LValue){.tag=L_STORE,.continuation=c->store};
}
static LMStore *lm_store(LValue v) {
  if(v.tag!=L_STORE || !v.continuation) l_fail("invalid store");
  return v.continuation;
}
static void lm_cancel(LMContinuation *k) {
  lm_discard(k->captured,NULL);
  lm_release_continuation(k);
}
static void lm_destroy_store(LMStore *s) {
  while(s->children) {
    LMStore *child=s->children;s->children=child->next;
    lm_destroy_store(child);
  }
  while(s->detached) {
    LMContinuation *k=s->detached;s->detached=k->next;lm_cancel(k);
  }
  while(s->first) {
    LMItem *node=s->first;s->first=node->next;
    if(node->value.tag==L_STORE) lm_destroy_store(lm_store(node->value));
    l_arena_clear(&node->owned);lm_release(node);
  }
  lm_release(s);
}
static void lm_close_store(LMFrame *f,LValue v) {
  LMCleanup *c=f->cleanups;
  if(!c || c->store!=lm_store(v)) l_fail("invalid store cleanup");
  f->cleanups=c->previous;
  lm_destroy_store(c->store);lm_release(c);
}
static void lm_append(LContext *ctx,LMStore *s,LValue v) {
  LMItem *node=lm_allocate(sizeof(*node));
  l_arena_open(&node->owned);
  if(v.tag==L_STORE) {
    /* Transfer the live elements in constant time. Already removed children
       keep their original cleanup scope. */
    LMStore *old=lm_store(v), *child=lm_allocate(sizeof(*child));
    child->first=old->first;child->last=old->last;child->length=old->length;
    old->first=old->last=NULL;old->length=0;
    node->value=(LValue){.tag=L_STORE,.continuation=child};
  } else node->value=v.tag==L_RESUMPTION?v:l_copy(ctx,&node->owned,v);
  if(s->last) s->last->next=node;else s->first=node;
  s->last=node;s->length++;
}
static LMContinuation *lm_claim(LValue token) {
  LMContinuation *k=token.continuation;
  if(token.tag!=L_RESUMPTION || !k || !k->store || k->consumed) l_fail("ContinuationAlreadyResumed");
  LMContinuation **link=&k->store->detached;
  while(*link && *link!=k) link=&(*link)->next;
  if(!*link) l_fail("invalid continuation owner");
  *link=k->next;k->next=NULL;k->store=NULL;
  return k;
}
static void lm_visit_handles(LValue v,LMStore *s,LMContinuation **pending) {
  if(v.packed) return;
  if(v.tag==L_RESUMPTION) {
    if(!s) {lm_cancel(lm_claim(v));return;}
    LMContinuation *k=v.continuation;
    if(k->consumed || k->target) l_fail("ContinuationAlreadyResumed");
    if(k->store) {
      if(k->store!=s) l_fail("invalid continuation owner");
    } else {
      if(*pending) l_fail("multiple active delimiters");
      *pending=k;
    }
  } else if(v.tag==L_CLOSURE || v.tag==L_VECTOR || v.tag==L_MATRIX ||
            v.tag==L_PRODUCT || v.tag==L_SUM || v.tag==L_RECORD) {
    for(size_t i=0;i<v.length;i++) lm_visit_handles(v.items[i],s,pending);
  }
}
static LValue lm_push(LContext *ctx,LArena *dst,LValue store,LValue value) {
  LMStore *s=lm_store(store);
  if(ctx->allocated>=ctx->element_limit) l_fail("ResourceExhausted: element budget");
  ctx->allocated++;
  LMContinuation *k=NULL;
  lm_visit_handles(value,s,&k);
  if(k) {
    k->pending=l_copy(ctx,&k->clause_arena,value);
    k->target=s;
    return l_unit();
  }
  lm_append(ctx,s,value);return l_unit();
}
static LValue lm_size(LContext *ctx,LArena *dst,LValue store) {
  return l_number(L_NAT,lm_store(store)->length);
}
static LValue lm_take(LContext *ctx,LArena *dst,LValue store,LValue index) {
  LMStore *s=lm_store(store);
  size_t n=index.number;
  if(n>=s->length) l_fail("BoundsError: store index");
  LMItem *prev=NULL,*node=s->first;
  while(n--) {prev=node;node=node->next;}
  if(prev) prev->next=node->next;else s->first=node->next;
  if(s->last==node) s->last=prev;
  s->length--;
  LValue v=node->value;
  if(v.tag==L_STORE) {
    LMStore *child=lm_store(v);
    child->next=s->children;s->children=child;
  } else v=l_copy(ctx,dst,v);
  l_arena_clear(&node->owned);lm_release(node);
  return v;
}
static LValue lm_drop_owned(LContext *ctx,LArena *dst,LValue token) {
  lm_visit_handles(token,NULL,NULL);return l_unit();
}
static LMFrame *lm_wake(LContext *ctx,LMFrame *f,LArena *arena,LValue *out,LValue token,LValue response) {
  LMContinuation *k=lm_claim(token);
  LMFrame *root=k->delimiter->owner,*captured=k->captured;
  *k->response=l_copy(ctx,k->response_arena,response);
  root->pc=k->owner_pc;root->caller=f;root->dst=arena;root->result=out;
  lm_release_continuation(k);
  return captured;
}
static LMFrame *lm_return(LContext *ctx, LMFrame *f, LValue value) {
  lm_check_guards(ctx,f,value);
  value=lm_build(ctx,f,value);
  LMFrame *caller=f->caller;
  if(f->clause) {
    LMContinuation *k=f->clause;
    LMDelimiter *d=k->delimiter;
    if(k->target) {
      LMFrame *root=d->owner,*after=root->caller;
      if(!after || k->previous_boundary) l_fail("invalid transfer boundary");
      *root->result=l_copy(ctx,root->dst,value);
      root->caller=NULL;root->result=NULL;root->dst=NULL;
      LMStore *s=k->target;k->target=NULL;
      f->clause=NULL;lm_free(f);
      k->store=s;k->next=s->detached;s->detached=k;
      lm_append(ctx,s,k->pending);
      k->pending=l_unit();
      l_arena_clear(&k->clause_arena);
      return after;
    }
    value=l_copy(ctx,d->destination,value);
    if(!k->consumed) lm_discard(k->captured,d->owner);
    lm_cleanup_to(d->owner,d->cleanups);
    LMContinuation *boundary=k->previous_boundary;
    f->clause=NULL;lm_free(f);lm_release_continuation(k);
    return lm_deliver(ctx,d,value,boundary);
  }
  if(f->result) *f->result=value;
  lm_free(f);
  return caller;
}
static void lm_handle(LMFrame *f, LMDelimiter *d, LHandler *operations, size_t count,
                      LValue *result, int exit_pc) {
  *d=(LMDelimiter){.owner=f,.result=result,.exit_pc=exit_pc,
    .destination=operations[0].destination,.outer_cleanups=f->cleanups};
  LMCleanup *scope=lm_allocate(sizeof(*scope));
  scope->delimiter=d;scope->previous=f->cleanups;f->cleanups=scope;d->cleanups=scope;
  for(size_t i=0;i<count;i++) operations[i].machine_delimiter=d;
}
static LMFrame *lm_request(LContext *ctx, LMFrame *f, LArena *arena, LValue *response,
                          LValue evidence, LValue request, bool abortive) {
  LHandler *h=l_effect_handler(evidence);
  LMDelimiter *d=h->machine_delimiter;
  if(!d) l_fail("UnhandledEffect");
  LMContinuation *k=lm_allocate(sizeof(*k));
  *k=(LMContinuation){.captured=f,.owner_pc=d->owner->pc,.response=response,
    .response_arena=arena,.delimiter=d,.previous_boundary=d->boundary};
  l_arena_open(&k->clause_arena);
  /* A borrowed request is an exclusive loan of the suspended frame.
     The checked handler must return it before resuming that frame. */
  if(h->borrowed) {
    if(abortive) l_fail("borrowed request lost its continuation");
  } else request=l_copy(ctx,&k->clause_arena,request);
  if(abortive) {
    k->consumed=true;
    lm_discard(f,d->owner);
    lm_cleanup_to(d->owner,d->cleanups);
  }
  LValue args[]={evidence,request};
  if(!evidence.machine) l_fail("missing native effect dispatcher");
  LMFrame *clause=evidence.machine(ctx,&k->clause_arena,d->owner,NULL,args,2);
  clause->continuation=k;clause->clause=k;
  return clause;
}
static LMFrame *lm_resume(LContext *ctx, LMFrame *f, LValue *result, LValue token, LValue response,
                         bool tail) {
  LMContinuation *k=token.continuation;
  if(!k || k->consumed) l_fail("ContinuationAlreadyResumed");
  k->consumed=true;
  *k->response=l_copy(ctx,k->response_arena,response);
  k->delimiter->owner->pc=k->owner_pc;
  LMFrame *captured=k->captured;
  if(tail) {
    LMFrame *root=f;
    while(root && root->clause!=k) root=root->caller;
    if(!root) l_fail("invalid tail resumption boundary");
    root->clause=NULL;
    k->delimiter->boundary=k->previous_boundary;
    lm_discard(f,k->delimiter->owner);
    lm_release_continuation(k);
  } else {
    k->resumer=f;k->resumer_result=result;
    k->delimiter->boundary=k;
  }
  return captured;
}

static LMFrame *lm_apply_once(LContext *ctx,LMFrame *f,LArena *arena,LValue *out,LValue fn,LValue args) {
  LMContinuation *k=fn.continuation;
  if(!k || k->target || args.length!=1) l_fail("invalid affine call");
  if(k->store) return lm_wake(ctx,f,arena,out,fn,args.items[0]);
  return lm_resume(ctx,f,out,fn,args.items[0],false);
}
