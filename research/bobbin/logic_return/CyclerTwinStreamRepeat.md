# Feed the live bank into the next stream

The [first stream](CyclerTwinStream.md) updates a two-letter bank in
five sweeps per input bit. Write `run v w` for the entire updated
binary word. Here the length of that result chooses a continuation
and the continuation operates on that very word.

This is a theorem about the five-appendant source. The binary queue
is initialized once. Successive sweeps consume every old bit once,
under the same cyclic list of five appendants. A sweep count specifies
a source observation date. It supplies no extra clock to the machine.

## One transition

A call consists of a finite body and a table of five final FIFO states.
The body concatenates any of the following.

* A copy of the updated bank.
* A unary register of the updated length, using any of the five labels.
* Five arbitrary texts, of which the computed residue selects one.

With initial bank `v`, stream `w`, updated bank `u = run v w` and
`i = length(u) mod 5`, the body is prefixed to state number `i`.
This takes exactly `5 length(w) + 98` sweeps. In particular the body
can keep one bank and select the program for a fresh stream `f(i)`.
Five sweeps per fresh bit later, the single queue holds the high labels
of `run u (f i)` followed by an arbitrary fixed text. The first bank
has both supplied the branch test and survived as data.

The compiler has three stages.

1. Each seed copy receives phase history `00444` on zero or `04440`
   on one. Between seeds sit fixed texts wrapped in delayed bit fields.
   These fields convert to a common all-four history and back. Only
   the final field returns the rotated history closing the sweep.
   Every seed updates in parallel. The position of each bit field
   depends on the program and the input length alone.
2. At 63 further sweeps one copy can become a train of any chosen
   digit, one per updated entry. Another copy can become the
   complemented bank. Fixed controls surround each copy.
3. In 35 sweeps the [Dial](../logic_dial/README.md) uses trains of
   threes at its pulse sites. Output states and intermediate texts
   may have different lengths. A second complement restores each
   bank that is to remain live. Other trains implement the unary
   registers.

These are successive effects of the original appendants. In particular
nobody reads out a total and installs its successor.

## More calls and the price of the horizon

A call may emit the installation of an entire new call. Every fixed
text in the next installation is selected with its appropriate delay
fields. Every bank position is filled by a retained copy. The resulting
FIFO state equals the initial scan of the next installation. From that
point equality holds at every later sweep. This includes eventual
source exhaustion.

The number of continuations is still fixed in advance. Let `B(c)` count
seed copies in a call. A selector with row lengths summing to `k`
uses exactly `50 k` banks. Each recursively prepared bank is flanked by
two selected texts, each needing at least 250 copies in this compiler.
Two further selectors contribute at least 500. Thus

```
B(proceed f c) >= 501 B(c) + 500
B(prepare c fs) + 1 >= 501^length(fs) (B(c) + 1).
```

Each original bank entry takes five actual bits per copy. For a fixed
call the bound is linear in seed length plus a quartic in stream
length. Across a growing number of calls even the spare bank count
grows exponentially. These lower bounds apply to this particular
construction. They leave open whether one can regenerate the
selectors on a recurrent orbit.

## Independent binary replay

Run from the repository root.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_repeat 0011
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_repeat 0101
```

The seed is `01` and continuation streams for residues 0 through 4
are `0, 1, 0, 1, 1`. Both installations have 88,185,938,555 bits.
A binary concatenation DAG represents repeated literal substrings.
Its evaluator sweeps the binary rule list, including all low bits.
It checks both the intervening program and the final bank.

| Input | Updated bank | Next stream | Bank after 123 sweeps | Source commands |
| --- | --- | --- | --- | ---: |
| 0011 | 1101101101 | 0 | 01010010100101001 | 6,030,880,994,404 |
| 0101 | 1011010110101 | 1 | 110111011011101101 | 6,031,435,275,255 |

The sizes count source bits and source commands. This gives no
complexity lower bound for explicit Rule 30 prediction and establishes
no physical halt signal.

## Lean

The namespace is
`Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel`.
The files under `Rule30/BobbinLogicReturnCyclerTwinStream` end with
the following names.

| Suffix | Main statements |
| --- | --- |
| Buffer, Copies | `waiting`, `computed`, `sameWidth` |
| Cells, Panel | `installed`, `programmed` |
| Call | `computedCall`, `five`, `again` |
| Repeat | `resume`, `twiceRun`, `many`, `allFuture`, `halts` |
| Space, Budget | `space`, `same`, `costExact`, `overhead`, `lowerBound` |
