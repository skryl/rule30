# Two stationary reads of a generated cyclic tag tape

A bank of freely concatenable 272-cell records has a common return every
17 ticks, translated 17 sites east. It supports the cyclic tag program
**(11, 00)**. A one appends the current pair, a zero appends nothing, and
each deletion changes phase. With any even-length input, the two output
streams on the same Rule 30 orbit agree exactly with the next two tapes
after complete passes through the source. The streams are interleaved.

There is also a **fixed local halting event** for a restricted input
family. A separate theorem rules out extending that event, or any other
bounded spacetime test, to all even inputs using this same direct layout.
The program has elementary source dynamics. Neither result establishes
universality.

## Seed and chronology

Number records from 1 in arrival order. Record i initially occupies
sites −272i through 271−272i. Increasing site numbers go east. All
remaining records, including record 0, repeat the blank. Both periodic
exteriors stay fixed across all inputs and lengths.

Each record has an occupancy input X and a selector Y. Starting with the
blank tile in [cyclic_bank.py](cyclic_bank.py), change only offset 241
for X and a disjoint 38-site mask for Y. The physical bit at 241 starts
as the complement of X. The input needs no source trajectory.

The following sites are relative to −272i, with ordinary tick zero at the
initial row. Write Q for X AND Y.

| Tick | Sites | Physical contents |
| --- | --- | --- |
| 0 | 241 | complement of X |
| 1 if Y is one, 16 otherwise | 241 + tick | X |
| 2 | 239, 241, 242 | X AND NOT Y, complement of Q, X |
| 4 and 5 | 241 | Q on both ticks |
| 9 | 244, 245, 246 | Q, Q, X |
| 17 | 17 through 288 | exact initial record |

All slots at tick 9 exist simultaneously. The last cell distinguishes
an occupied pair 00 from an absent pair. For every i the same triple
subsequently reaches these two fixed positions.

| Ordinary tick | Station | Triple | Five-site clock |
| --- | --- | --- | --- |
| 272i + 9 | first | 244,245,246 | 267,271,279,296,297 |
| 272i + 43 | second | 278,279,280 | 301,305,313,330,331 |

Each clock reads **01000** exactly on its alignment ticks, including the
initial empty record at i = 0. The receivers apply fixed predicates at
every tick. At the first station, sites 244 and 245 supply the actual
letters when site 246 is one. The next tick at 245 is X AND NOT Y by
the Rule 30 update. At the second station the two returning letters at
278 and 279 are separate selection bits. Sites 299 through 302 contain
the physical template **1100**. With occupancy 280 set, the first bit
marks the 11 pair and the second marks the 00 pair.

Slots hold their data in place within a moving record. The predicates
and concatenation of occupied letters describe the record format. Empty
slots remain present, and the four template bits are fixed even on a
rejected pair. There is no physical compaction operation. The two
stationary streams overlap in time, so a second pass can process an early
slot while a later first-pass slot is still approaching. This works
because all emitted lengths are even and each occupied pair begins at
phase zero.

[returnRow](../../../Rule30/CyclicBank.lean) proves the whole-line recurrence.
[stored](../../../Rule30/CyclicBankPort.lean) gives the simultaneous writes,
[reread](../../../Rule30/CyclicBankStream.lean) equates the whole physical word
with the all-tick first stream, and [second.exact](../../../Rule30/CyclicBankGate.lean)
excludes other second-station reads.

## Two input formats

For any even-length tape, set one X per source letter, with selectors
alternating 1,0. Each source bit has a separate, independently editable
raw cell. [arbitrary](../../../Rule30/CyclicBankPairs.lean) proves that the first
stream is the tape remaining after consuming every initial letter once.
The second stream is the result of consuming every letter of that new
tape once. That second result is a sequence of 1100 blocks. A further
full source pass gives the same tape, including the empty case.

For a smaller seed, one record can encode an input pair X0 when Y is one
and 0X otherwise. In this layout use any number of low records with
bits d₁ through dₙ followed by a single high record with bit x. The
source input is then (0d₁)…(0dₙ)(x0). The first tape contains 00 for
each set d and then 11 if x is one. The second tape is empty for x = 0
and 1100 for x = 1. The number of independently chosen low writes
waiting on the row can be arbitrarily large.

## Two physical interventions

* Flip the last record's generated occupancy cell at tick 1, at site
  242−272(n+1). Every future row now agrees with the opposite x trial.
  In the ordinary trials no edits take place.
* In a separate diagnostic on any occupied record i, change either or
  both actual tick-9 letters at 244−272i and 245−272i. Both stationary
  ports receive the altered pair. The occupancy, both clock words and
  all four template bits at the corresponding reads are unchanged.
  A first-letter flip also inverts the Rule 30 output at 245 one tick
  after the first read. No claim about unaffected future western records
  is needed for this diagnostic.

| Pair after diagnostic edit | Selected slots at the second port |
| --- | --- |
| 00 | empty |
| 01 | 00 |
| 10 | 11 |
| 11 | 1100 |

[marked.reroute](../../../Rule30/CyclicBankTrial.lean) proves the complete
alternative future. [pairKeep](../../../Rule30/CyclicBankKeep.lean) gives the
34-tick recurrence for every edited pair with an unchanged eastern bank.
[channels](../../../Rule30/CyclicBankBranch.lean) proves the raw station contents,
and [reprocess](../../../Rule30/CyclicBankPairs.lean) checks the corresponding two
source steps with any older suffix.

## All-time detector and limit

In the one-high family only, five simultaneous zeros at **291 through
295** occur exactly at tick **272(n+1) + 55** if x = 0. Equivalently the
six-bit temporal word **110011** at **site 292** starts exactly at tick
**272(n+1) + 53** and finishes five ticks later. Both tests run on all
ticks. Both stay quiet forever on x = 1. The event comes after both
reads of the last record. Its time need not be the source halt time.
[marked.correct and marked.temporal](../../../Rule30/CyclicBankMark.lean) prove
the equivalences. The answer for these inputs depends on the single x
bit. The other writes affect the generated tape and its length.

In the general alternating layout an absent high record is a local fact.
Halting requires the absence of **every** occupied high record.
[obstruction](../../../Rule30/CyclicBankResult.lean) proves that no fixed finite
spacetime window and event predicate can recognize this by eventual
occurrence for all even inputs. Even if the predicate knows the exact
time, recurrence reduces each possible witness to a bounded interval of
the initial row. A halting all-zero input can have two editable high
positions farther apart than that interval. At least one can be switched
without changing the witness, giving a nonhalting input of equal length.

This bank supplies arbitrarily many prepared slots on one orbit. A
reusable queue would still need to route newly selected appendants into
fresh slots and keep that process going beyond these two interleaved
passes. Extending the halting test requires information to meet across
unbounded distances, outside the exact translated-return invariant.

## Replay

```sh
python3 -m research cyclic_bank 101 --switch 0 --backend python
python3 -m research cyclic_bank 101 --switch 1 --backend python
python3 -m research cyclic_bank 01101100 --even --backend python
python3 -m unittest discover -s tests -p test_cyclic_bank.py -v
lake build Rule30.CyclicBankResult
```

The example with prefix 101 and x = 0 starts from 01000100. It writes
0000, then reads an empty second tape. The five-zero event occurs at
tick 1143. Flipping site −846 at tick 1 produces the other trial.
The replay checks finite raw light cones. The Lean proofs cover all
lengths, all ticks, and permanent silence of the control.
