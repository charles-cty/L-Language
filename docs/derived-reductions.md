# Vector reductions

The [prelude](../stdlib/prelude.l) defines the vector reductions in L. The
caller selects the dictionaries through the ordinary function call rules.
Execution uses the library bodies and the same checks and resource limits
as other L functions.

| Function | Definition | Empty input |
|---|---|---|
| `sum` | Right fold with addition and seed 0 | 0 |
| `product` | Right fold with multiplication and seed 1 | 1 |
| `sums` | A separate right fold for each nonempty prefix | Empty vector |
| `minimum` and `maximum` | Left fold from the first item with the selected order | Bounds error |
| `all` and `any` | Universal and existential quantification over a Bool vector | true and false, respectively |

A fold checks each intermediate operation. For example, `sums` can fail
on an I64 prefix even when the full vector's right fold succeeds.
Allocation and step costs follow the library code, including temporary
vectors and calls to dictionary methods.

The [reduction tests](../tests/derived_reductions.ml) check the ordinary
call representation, both execution backends, the fold order, and the
intermediate overflow behavior.
