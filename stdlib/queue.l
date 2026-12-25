module Queue

// Removing index zero gives FIFO order. Neither operation duplicates T.
signature fun push[T](items:borrow mut Store[T],item:T) end
fun push[T](items:borrow mut Store[T],item:T) do
    storePush(items,item)
end

signature fun pop[T](items:borrow mut Store[T]) => (item:T) end
fun pop[T](items:borrow mut Store[T]) => (item:T) do
    return storeTake(items,0)
end
