# A growing array of two-input gates

Load any n triples XYZ and a final pair AB as literal sites.
On one unedited Rule 30 orbit, every old triple repeatedly computes

    Z XOR ((NOT X) AND Y).

The target is on the same right-moving ray as the original Z.
All n results occur in one row, 37 ticks after every checkpoint.
The initial patch is **linear in n**, with fixed left period 12,238
and a blank right side.

On this same orbit the active pair computes the same nonlinear
function of its two operands. Its output controls both new cells in
the next pair. This repeats indefinitely. At checkpoint r all n old
triples and all r+1 active pairs so far are visible together. Each
new pair also has a gate that responds at the common 37-tick delay.

[Linear-size seed](../../../Rule30/RecurrentCoupleDense.lean) ·
[Local contact](../../../Rule30/RecurrentCouple.lean) ·
[Next pair](../../../Rule30/RecurrentCoupleRun.lean) ·
[Gate intervention](../../../Rule30/RecurrentCoupleDrive.lean) ·
[Independent inputs](../../../Rule30/RecurrentCoupleCausal.lean) ·
[Common rows](../../../Rule30/RecurrentCoupleBoard.lean) ·
[Direct replay](recurrent_couple.py)

## One contact

Write y = site − tick. The first pair is at y = 69, 70 at tick 0.
X and Y are arbitrary. At tick 3, sites 66 through 69 in order read

    1, NOR(X,Y), NOT X, Y.

At tick 4 the next two adjacent Rule 30 gates give X and Y again
at sites 67 and 68. Calling their actual outputs U and V, site 59
at tick 21 reads G = (NOT U) AND V. The next contact presents
(G, NOT G).

The proof covers independently toggling either or both first cells,
either or both copied cells, and the output of the nonlinear gate.
These five choices can be combined in one test. The resulting
102-cell packet and the left control tape are certified for both
incoming phases. In particular, once U and V are set, the result
depends on the values **at those two sites**, even when they differ
from the initial operands. Flipping only the nonlinear output
changes both cells of every subsequent pair and preserves every
earlier pair on the long schedule. On the compact seed the same
change leaves every loaded triple and its gate undisturbed. The
proof covers both independent operand changes and a separate
change at the result, after any number of allocations.

## Direct replay

```sh
python3 -m research recurrent_couple 01 000 010 011 111
python3 -m research recurrent_couple 01 --edit 0 copy-y
python3 -m research recurrent_couple 01 --edit 0 gate
```

The four old triples give targets 0, 1, 0, 1 at tick 37. The short
schedule has one contact every 468 ticks, shifted 216 sites left.
Starting with 01, the first gate produces 1, so the next pair is 10.
Either of the displayed edits changes this gate to 0, so the next
pair is 01.

| Contact | First tick | First site | Pair | Gate tick | Gate site | Gate |
| ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 0 | 0 | 69 | 01 | 21 | 59 | 1 |
| 1 | 468 | −147 | 10 | 489 | −157 | 0 |
| 2 | 936 | −363 | 01 | 957 | −373 | 1 |

The replay evolves finite cones directly from the initial row.
The short schedule and long schedule start on the same seed.
The former checks the active sequence and initial array response.
Only the latter has the simultaneous archive guarantee.

## Literal inputs and addresses

Triple i occupies the 128-cell block starting at L = 512 + 128i.
Its X, Y, Z cells are at L+69, L+70, L+16. At time zero only
these sites and sites 69 and 70 of the initial active pair depend
on the inputs. Cells below −278 have a common periodic background
and cells from 512 + 128n onward are zero. No large simulation is
needed to construct the initial row.

For an exact long schedule let E(0) = 0. At index j compute

    P = 2^(12 × (3000 + 38 E(j)))
    M = 1668 for even j, 1660 for odd j
    E(j+1) = E(j) + 128 + M (P−1)/13.

Set N = 2n. Checkpoint 0 is tick 0. The interval from checkpoint
r to r+1 is M P at index j = N+r. The wait restores the older
regions in right-moving coordinates. The actual advance comprises
a number of turns congruent to 4 modulo 8, so the nonlinear output
chooses the incoming phase at the next pair.

At checkpoint r read the initial triples on their original y
coordinates. For each pair k from 0 through r put

    B = 19 (E(N) − E(N+k)).

For even k read B+69 and B+70. For odd k read B+63 and B+64, the
second copy of the pair. After 37 ticks read B+16 for even k and
B+11 for odd k. This is the complement of (NOT U) AND V on the
stored pair. Its earlier gate is at B+38 after 21 or 17 ticks
respectively.

The first checkpoint interval already exceeds 2^36000 ticks. The
large waits are entirely in the observation schedule. They add no
initial cells.

## A separate string layout

[RecurrentCoupleTape](../../../Rule30/RecurrentCoupleTape.lean) uses a
different seed with the full sparse spacing from the beginning.
It encodes zero as 01, one as 11, padding as 10, and the unique
input marker as 00. It places a pad after each input symbol and
keeps allocating zero and padding pairs beyond the marker. At
every checkpoint the 37-tick response is zero exactly for the
zero symbol. This second encoding can have a very large patch.

## Limits

The loaded triples act independently and their targets return to
their original values at every checkpoint. The advancing pair is
the one that controls allocation. Once it has issued its first
nonlinear result, later pairs alternate between 01 and 10. No
general operation selects an older triple and feeds its result to
the active pair. The observations here move with their respective
rays and do not implement a stationary halt signal.
