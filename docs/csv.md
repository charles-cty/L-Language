# CSV parsing and file normalization

[csv.l](../stdlib/csv.l) is an L module for byte-oriented CSV data. It uses
source loops, scoped buffers, an abortive error instance, and an opaque table.
[csv_io.l](../stdlib/csv_io.l) combines it with the file capability to normalize
CSV files. The application code uses the existing language constructs and
runtime primitives.

```text
signature total fn parse(input:Bytes) returns(result:Result[Table,Error]) end
signature total fn layout(table:Table) returns(result:(Bytes,Bytes,Bytes)) end
signature total fn inspect(input:Bytes)
    returns(result:Result[(Bytes,Bytes,Bytes),Error]) end
signature total fn encode(table:Table,limit:Nat)
    returns(result:Result[Bytes,Nat]) end
```

## Accepted grammar

Fields are separated by commas. Records end with LF or CRLF outside quoted
fields. A quoted field starts with a double quote at the start of a field.
Two double quotes inside it represent one quote. Quoted fields can contain
commas, CR, LF, NUL, and other byte values. After the closing quote, only a
separator, record terminator, or EOF is valid. Spaces have their ordinary byte
meaning; the parser does not trim them.

The grammar has these boundary cases:

| Input | Parsed rows |
|---|---|
| Empty file | No rows |
| LF or CRLF | One row with one empty field |
| `,` | One row with two empty fields |
| `a,` | One row with `a` and an empty field |
| `a` followed by LF | One row; the terminator adds no extra row |
| `""` | One row with one empty field |
| `"a""b"` | One row with the field `a"b` |

Rows can have different field counts. The parser treats input as bytes and
does not validate a text encoding. Values from 0 to 255 are valid bytes.

`Error` is an exported sum with a zero-based byte position:

- `UnexpectedQuote`: a quote occurred inside an unquoted field.
- `UnclosedQuote`: EOF occurred inside a quoted field; the position identifies
  the opening quote.
- `MissingSeparator`: a byte followed a closing quote without a separator.
- `BareCarriageReturn`: an unquoted CR was not followed by LF.
- `InvalidByte`: a Nat input element exceeded 255.

The scanner reports the first error it encounters. An unquoted CR checks its
required LF before consuming another element, so CR followed by an invalid Nat
element reports `BareCarriageReturn` at the CR. Resource failures keep their
terminal `ResourceExhausted` behavior.

## Table representation and cleanup

The opaque `Table` contains three immutable vectors: concatenated decoded field
bytes, cumulative field-end offsets into those bytes, and cumulative row-end
field counts. `layout` returns those vectors as values. Equal adjacent field
ends represent empty fields. Row-end counts preserve empty fields and varying
row widths. Clients can read or copy a layout; table construction remains
inside the defining module.

The scanner reserves at most the input length for decoded bytes and the input
length plus one for each index table. It tracks the initialized buffer lengths
against the consumed input prefix. Syntax errors request a private Fail
instance. The public parser catches that instance and returns `Err(error)`.
The failure path restores and clears all nested buffers before it publishes
the error. Successful publication copies the complete table into the caller's
result arena. Table printing uses the existing opaque representation marker.

## Canonical encoding and files

`encode` quotes every field, doubles each embedded quote, and ends every record
with CRLF. Re-parsing that byte sequence preserves the rows and field bytes.
The `limit` argument specifies the output buffer capacity. If a write chunk
does not fit, the function returns `Err(required)`, where `required` is the
current encoded prefix length plus the size of that first rejected chunk.
This is a local lower bound on required capacity. Embedded quote escapes and
CRLF are two-byte chunks. The partial buffer stays private and is reclaimed.

The file interface is:

```text
fn normalize(source:String,destination:String,limit:Nat)
    returns(result:Result[Nat,Error]) effects {files}
```

It reads and closes the input, parses it, completes canonical encoding, then
opens the destination. Success returns the encoded byte count. Its errors are
`ReadError(String)`, `ParseError(Csv::Error)`, `OutputLimit(Nat)`, and
`WriteError(String)`. Read, parse, and output-limit failures preserve an
existing destination. Source and destination can identify the same file
because reading completes before writing begins. A write or close failure can
leave a partial destination under the ordinary file primitive's contract.

```sh
dune exec lc -- prove examples/csv.l --json _build/csv.json
dune exec lc -- replay examples/csv.l -o _build/csv.json
dune exec lc -- build examples/csv.l --sanitize -o _build/csv
_build/csv
dune exec lc -- run examples/csv_normalize.l --entry normalize \
    --arg '"input.csv"' --arg '"output.csv"' --arg 65536
```

The fixed example prints
`Ok(([97,98,44,99,100,34,101],[1,4,4,7],[2,4]))`.

## Verification and validation

The source invariants prove parser buffer capacity and loop termination. The
encoder's loop measures and nested boundary invariants prove termination.
The encoder bounds each row end by the number of fields and each field
end by the data length. Its field helper requires a valid field index.
These bounds preserve the offsets of parser-produced tables and let the
verifier check indexing without assuming a global layout invariant.
Reports use [the current rules](implementation-status.md#proof-rules). The scalar VC encoder treats each dynamic vector
length as a distinct nonnegative symbol, including projections from records.
It retains dimension-binder substitution where an explicit witness exists.
The CSV grammar, offset monotonicity, and parse/encode inverse are checked by
the integration models; they are not claimed as universally proved source
contracts. Bounds, initialization, allocation, arithmetic, and cleanup guards
remain enabled in both backends. Lean/Rocq mechanization remains deferred.

[csv.ml](../tests/csv.ml) compares the scanner with an independently structured
recursive field parser. It exhausts inputs up to length four over a quote,
comma, CR, LF, and ordinary-byte alphabet. Structured tables add binary bytes,
embedded line endings, empty fields, and escaped quotes. Successful cases
compare complete layouts and parse/encode roundtrips; rejected cases compare
error kinds and exact positions. Capacity checks cover both sides of the
required boundary and two-byte chunk rejection.

Native cases use ASan/UBSan. File tests compare actual output bytes, preserve a
sentinel on pre-write failures, check missing inputs and unwritable targets,
and repeat failed conversions under a 32-descriptor limit. Interpreter tests
also compare descriptor counts. Global resource exhaustion remains distinct
from syntax and explicit output-capacity errors. Dynamic-length tests reject
an equality between unrelated record fields.
