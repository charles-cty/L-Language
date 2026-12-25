#include "l_runtime.h"
#include <assert.h>
#include <pthread.h>

/* The runtime thread owns all records. Each worker gets a read-only span
   and one output slot. The owner retains the block until both joins. */
typedef struct {
  const int64_t *lanes;
  size_t length;
  int64_t sum;
} ReadJob;

static void *sum(void *p) {
  ReadJob *job=p;
  for(size_t i=0;i<job->length;i++) job->sum+=job->lanes[i];
  return NULL;
}

int main(void) {
  LArena src, dst;
  l_arena_open(&src);
  l_arena_open(&dst);
  LContext ctx={.element_limit=30};
  LValue a=l_vector(&ctx,&src,4,true,L_I64);
  assert(a.lease->bytes==4*sizeof(int64_t));
  for(size_t i=0;i<4;i++) l_put(a,i,l_number(L_I64,(int64_t)i));
  LValue i=l_number(L_NAT,1), seven=l_number(L_I64,7);
  LValue next=l_overlay_impl(&ctx,&src,a,i,seven,false,true);
  assert(next.lease==a.lease && l_get(next,1).number==7);
  LValue snapshot=l_copy(&ctx,&dst,next);
  assert(snapshot.lease!=next.lease && snapshot.scalars!=next.scalars);

  pthread_t threads[2];
  ReadJob jobs[]={{snapshot.scalars,2,0},{snapshot.scalars+2,2,0}};
  for(int t=0;t<2;t++) assert(!pthread_create(&threads[t],NULL,sum,&jobs[t]));
  LValue changed=l_overlay_impl(&ctx,&src,next,i,l_number(L_I64,11),false,true);
  assert(changed.scalars!=snapshot.scalars && l_get(changed,1).number==11);
  a=l_replace(next,changed);
  assert(a.lease==next.lease);
  LAllocation *record=a.lease;
  LValue unrelated=l_vector(&ctx,&src,2,true,L_NAT);
  LValue moved=l_finish(&ctx,&dst,&src,a);
  assert(moved.lease==record && record->arena==&dst);
  assert(src.top==unrelated.lease && src.top->previous==NULL);
  unrelated=l_replace(unrelated,l_copy(&ctx,&src,snapshot));
  assert(src.top==unrelated.lease && src.top->previous==NULL);
  l_arena_clear(&src);
  for(int t=0;t<2;t++) assert(!pthread_join(threads[t],NULL));
  assert(jobs[0].sum==7 && jobs[1].sum==5);
  assert(l_get(moved,1).number==11 && l_get(snapshot,1).number==7);
  assert(ctx.allocated==14);

  /* Typed slice access must also accept descriptor vectors from erased code. */
  LValue lanes[]={l_number(L_NAT,3),l_number(L_NAT,7)};
  LValue descriptors={.tag=L_VECTOR,.length=2,.items=lanes};
  assert(l_view_lane(descriptors,1,L_NAT)==7);
  l_view_store(descriptors,1,11,L_NAT);
  assert(l_get(descriptors,1).number==11);
  assert(l_view_lane(moved,1,L_I64)==11);
  l_view_store(moved,1,-7,L_I64);
  assert(l_get(moved,1).number==-7);
  LValue flags=l_vector(&ctx,&dst,2,true,L_BOOL);
  l_view_store(flags,1,1,L_BOOL);
  assert(l_view_lane(flags,0,L_BOOL)==0 && l_view_lane(flags,1,L_BOOL)==1);
  LContext budget={.steps=SIZE_MAX-2,.step_limit=SIZE_MAX,.step_site="before"};
  assert(!l_try_ticks(&budget,3,"too many"));
  assert(budget.steps==SIZE_MAX-2 && !strcmp(budget.step_site,"before"));
  assert(l_try_ticks(&budget,2,"last"));
  assert(budget.steps==SIZE_MAX && !strcmp(budget.step_site,"last"));
  assert(!l_try_ticks(&budget,1,"too many"));
  l_arena_clear(&dst);
  assert(!l_active_arenas);
}
