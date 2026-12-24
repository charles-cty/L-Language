#include "l_runtime.h"

int main(void) {
  printf("LValue %zu, scalar lane %zu, LAllocation %zu\n",
         sizeof(LValue), sizeof(int64_t), sizeof(LAllocation));
}
