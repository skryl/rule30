# A returning tape of independent half adders

Load any number of bit pairs. Every pair goes through an addressed
read and a half adder every 15 ticks. The **entire row returns 15
sites to the right** at the end of each cycle. This includes every
operand, every address and the cells between records. At one fixed
station, sites 215 and 222 give the carry and sum of successive
pairs. A single fixed detector reports **all** carries, with no
false hits or deadline.

A [programmable version](#a-different-gate-in-every-record) takes a
four-bit opcode with each pair. Different records can run different
Boolean operations at the same time. Each operation reuses its own
two inputs. One stationary output cell receives the results in order.

## Following the first six pairs

```sh
python3 -m research quick_library_train 101100 110110
```

| Pair number | Operands | Tick | Carry at 215 | Sum at 222 |
| --- | --- | --- | --- | --- |
| 0 | 11 | 7 | 1 | 0 |
| 1 | 01 | 307 | 0 | 1 |
| 2 | 10 | 607 | 0 | 1 |
| 3 | 11 | 907 | 1 | 0 |
| 4 | 01 | 1207 | 0 | 1 |
| 5 | 00 | 1507 | 0 | 0 |

The word **1111101001100011** at sites 215 through 230 occurs at
ticks 7 and 907 and never again. In general it occurs exactly at
300n + 7 for pairs n with both inputs high. Blank pairs on either
side of the data make no reports.

## The operation inside a record

Record i starts at −300i. In cycle k set s = −300i + 15k and measure
the following times from tick 15k. The table uses physical addresses
relative to s, without any further shift during the cycle.

| Tick | Sites | Values |
| --- | --- | --- |
| 0 | 212, 214, 215 | a, b, NOT b |
| 1 | 213, 214, 215, 216 | NAND(a,b), a, a OR NOT b, a XOR b |
| 2 | 214, 217 | b, b |
| 3 | 214, 218 | a AND b, NOT (a XOR b) |
| 7 | 215, 222 | a AND b, a XOR b |
| 9 | 217 | a XOR b |
| 11 | 215 | a AND b |
| 15 | 227, 229, 230 | a, b, NOT b |

At tick 1, a selects site 213 if high and 215 if low. The selected
site holds NOT b and the other holds one. Rule 30 at site 214
therefore writes b at tick 2 and the carry at tick 3. The carry
and sum later appear in parallel at tick 7.

Two comparisons check the memory dependency. Neither is required
for ordinary execution.

* Supply NOT c to just the selected cell at tick 1. Site 214 then
  holds c at tick 2 and a AND c at tick 3.
* Also set site 216 to a XOR c at tick 1. The **whole resulting
  row** equals the ordinary row with that record initialized to
  a,c. This holds for any record and cycle and for all other
  records at once. Every later gate and report follows the
  substituted data.

## A different gate in every record

```sh
python3 -m research quick_library_train_program 678e 1011 1110
```

A 630-cell record stores g, a and b. Choose bit 2a + b of g as
the answer. This example uses XOR, NAND, AND and OR. At tick 630n
the four bits of opcode n are at sites 92, 156, 587 and 551, in
order from least significant to most significant. The operands are
at 229 and 464. Site 350 holds the answer seven ticks later.

A 20-cell clock word **11101101001011000101** at sites 13 through 32
marks exactly these answer times, including time slots occupied by
blank records. The answer is a separate bit. The 300-cell carry
version above has a single contiguous detector for the result itself.

Every record computes again after 15 ticks, shifted 15 sites right.
For record i in cycle k the answer is at site −630i + 15k + 350
at tick 15k + 7. The entire tape is recovered every 15 ticks,
including the original opcode and both arguments of a constant gate.
The copy observed at the station for record n uses k = 42n.

## How the initial row is made

The half-adder encoder reads a,b pairs. The programmable encoder
reads four opcode bits, least significant first, then a,b. Record
zero is the rightmost active record. In both encodings the unused
records repeat the same all-zero **input** record on both sides of
the patch. Their physical cells form a nonzero periodic pattern.
For a fixed opcode, every physical input site is a constant, a copy
of one operand or its complement. Two disjoint masks in each entry
of [the program table](../../../Rule30/QuickLibraryProgramData.lean)
implement the assignment. Only the opcode selects the table entry.
The exposed operands and opcode sites are part of this assignment.
Other copies near the gate participate directly in the calculation.

The [short-orbit construction](../../transit/columns/README.md) also uses
15-bit temporal columns to store independent data. Here the search
required several simultaneous traces to realize gates on that data.
It used coordinates moving right one site per tick. The
bit on ray j at the next tick is its current value XOR the OR of the
next two rays. Require each ray to have a 15-bit periodic trace.
Given two neighboring traces, the trace on their left is determined
by its starting bit. The XOR of the 15 toggles must vanish. Closing
paths of such adjacent traces gives periodic tapes. Searching four
paths together, one per input assignment, permits a literal input
at every site while testing for a nonlinear output during a cycle.
Changing the lengths of the surrounding paths aligns different
operations to a common output site.

The proof needs no search history. The first 48 cells are common
to all records of a given width. A 15-tick update in moving
coordinates uses only 30 cells of the next record. The Lean kernel
checks the return for each tile with this common prefix. Induction
gives the identical return on every cycle of any doubly infinite
sequence. A separate calculation tests every possible position of
the detector relative to the record, including windows straddling
two records.

## Verification and scope

Import [Rule30.QuickLibraryRewrite](../../../Rule30/QuickLibraryRewrite.lean)
and [Rule30.QuickLibraryProgramClock](../../../Rule30/QuickLibraryProgramClock.lean).
Use the namespace `Rule30.Quick.Seven.Library.Train`.

* `Belt.restored` and `Belt.encoded` establish the common return
  and the fixed periodic tails.
* `active`, `addition`, `station`, `report` and `correct` prove
  the operations and an exact simulation of a scanner looking for
  a jointly high pair.
* `selected`, `rewrite`, `preserved` and `reports` prove both
  comparisons and the later behavior after the two-cell change.
* `Program.literal`, `Program.active`, `Program.compile` and
  `Program.results` cover all 16 opcodes and the clock.

Run `python3 -m unittest discover -s tests -p test_quick_library_train.py`.
The Python checks use the raw masks to recompute the local
transitions and independently replay physical Rule 30 cones with
the native runner when available.

There is no bound on the number of preloaded records, and their
operations repeat forever. The ordinary orbit restores every record
to its initial logical value. Programming a later record from an
earlier result and allocating new independent data during a run
remain open.
