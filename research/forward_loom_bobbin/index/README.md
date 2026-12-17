# A truth table that Bobbin reads by growing its tape

[Lean theorem](../../../Rule30/ForwardLoomBobbinIndexFunction.lean) ·
[Replay](forward_loom_bobbin_index.py) ·
[Tests](../../../tests/python/forward_loom_bobbin/test_forward_loom_bobbin_index.py)

Give [Bobbin](../fifo/README.md) a truth table with any number
of input and output bits. For every input of the chosen width, **the
same source commands write the answers**. Each output has a slot and a
complementary slot five commands later. Exactly one of them writes.
The process repeats on the next two sweeps, with different appendants.

## A half-adder

The rows below give sum first, then carry. All four runs use the same
five rules, the same table and a 204-bit initial queue. A dash means the
command consumes a zero and writes nothing. X is `01000`.

| Input | Sum at 2697 | Inverse at 2702 | Carry at 2717 | Inverse at 2722 |
| --- | --- | --- | --- | --- |
| 00 | — | X | — | X |
| 10 | X | — | — | X |
| 01 | X | — | — | X |
| 11 | — | X | X | — |

With input 11, command 1915 appends P = `10000`. The first bit of the
new P reaches the front at command 2314 and causes a Z = `00110` write.
The fourth bit of Z triggers the carry write at 2717. The complement
commands at 1920, 2319 and 2722 all consume zeros. Commands start at zero.

```sh
python3 -m research forward_loom_bobbin_index 11 00,10,10,01 --all
python3 -m research forward_loom_bobbin_index 0101 00,10,01,11,00 --weight --delay 7
python3 -m unittest tests.python.forward_loom_bobbin.test_forward_loom_bobbin_index
```

The second example uses just five rows for all 16 inputs. It reads the
population count modulo four at commands 22932 and 23002.

## Why it selects the right row

Represent 0 by X and 1 by Y = `00100`. End the whole tape with four
zeros. The [growth law](../../../Rule30/ForwardLoomBobbinGrow.lean) gives three
successive sweeps at level d. A 0 contributes one Y throughout. A 1
contributes d copies of Y followed by X, then P, then Z, respectively.
The three corresponding head bits at offsets 1, 0 and 3 choose P, Z
and X. [Rail](../../../Rule30/ForwardLoomBobbinIndexRail.lean) checks both
polarities of those choices.

Choose any d ≥ 2. Each table bit occupies d input records. Use 10 for
a set bit and 01 for a clear bit, followed in either case by d−2 zeros.
Both alternatives grow to exactly 2d records. After d copies of Y, the
two distinguished records appear in opposite orders. The data control
which table bit reaches a predetermined command.

* Make a data word u of length N and weight K. Put its complement twice
  before the table and put u twice after it.
* At level d the records before the table have grown to 2N + 2d(N−K).
  Thus the record at offset 2N + 2d(N+j) + d is the first distinguished
  record of table bit K+j.
* With Q table bits the input has 4N+dQ records and weight 2N+Q,
  regardless of the data and the table entries. Every sweep therefore
  begins at a [common command](../../../Rule30/ForwardLoomBobbinIndex.lean).
  The [query proof](../../../Rule30/ForwardLoomBobbinIndexQuery.lean) combines
  that clock with the record offset.

For r output bits, copy input bit i exactly r·2ⁱ times in u, least
significant bit first. Then K is r times the address. Concatenate the
table rows in increasing order. For a symmetric function, r copies of
each bit suffice and the address is its population count. Each datum
is copied independently. The table can be prepared without the input.

## Scope

`Index.computes` quantifies over the input, arbitrary Boolean output
function, output position, delay and all three sweeps. The Lean parameter
m is d−2. Each slot includes a [moving Rule 30 sample](../../../Rule30/ForwardLoomBobbinTwinRead.lean)
at an authenticated command opening and the exact source queue after
the write. The replay executes the binary rules and checks their residue
FIFO after every sweep.

The full table costs exponentially many records in the input width.
Every nonempty table in this construction runs forever. A physical
reader still has to locate the command openings. The result supplies
finite Boolean computation and leaves both unbounded program control
and a stationary detector open.
