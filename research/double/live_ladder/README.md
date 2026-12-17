# Repeated two-counter transfers with increasing mass

`Rule30.DoubleLiveLadderFirst` imports the Lean proofs in
`Rule30.Two.Ladder`. The source program has ordinary unit increments,
zero tests with conditional decrements and a halt. One installation
works for all finite register inputs. After the first return an odd
total repeatedly increases by two. Both registers become arbitrarily
large on the same orbit, and each empties infinitely often.

The program has a decidable parity exit. This example leaves arbitrary
programs and universality open. The observer moves after the first
transfer pair. It keeps an active ray index and uses finite searches
in the orbit to select a later ray and phase. Selecting a new start
can be very expensive. No local circuit for this search is known.

## Program and stationary exit

| Label | Instruction |
| --- | --- |
| drain | If X is zero go to back0, else decrement X and go to addY |
| addY | Increment Y and go to drain |
| back0 | If Y is zero stop, else decrement Y and go to addX0 |
| back1 | If Y is zero go to boost, else decrement Y and go to addX1 |
| addX0 | Increment X and go to back1 |
| addX1 | Increment X and go to back0 |
| boost | Increment X and go to grow |
| grow | Increment X and go to drain |
| stop | Halt |

The eight running labels plus stop are implemented by `program`.
For initial X and Y equal to i and j, `encoder` uses the two raw trains
of [the first transfer](../live_transfer/README.md) on the center column
until time M = 64(3i + 2j + 6). Next it uses nine highs and one low,
repeated forever. A finite inverse calculation gives a patch of
31M/2 bits ending at site zero. The left tail has fixed period 155.
Every positive site is zero. The encoder takes no exit or later
transfer dates as inputs.

The complete 67-site word on sites −64 through 2 is monitored every
tick. `fires` proves it occurs exactly at time D = 64(2i + j + 2) + 59
if i + j is even, and never if the sum is odd. The late clock resets
the two right neighbors before each low. `terminal` and `decision`
identify the physical handoff at D. The first transfers use the same
four label cells and fifth zero-test cell at −121 as before.

`first` recovers the registers from missing beads using only the
current row and sufficient search fuel. Theorems `drain`, `addY`,
`back`, `addX` and `port` cover every fixed checkpoint. For example,
on the odd exit the first high at offset 62 + 128p from D gives
X = 2p − 1 and Y = 0. The even exit uses offset 126 + 128p and
X = 2p. In Python the search terminates on the first high. The mass
for the first moving gate can be read at the handoff itself.

## Reusable moving zero flags

Use a frame moving right at one cell per tick. A strobe lasts 310
ticks. Let P = 2^h. Ray h is the rightmost difference between the
current moving row and its image after P strobes. All of these rays
exist. Two physical ticks shift the left period by 29 cells. No
power of two returns it globally. Meanwhile 310 ticks fix its
phase. Finite propagation therefore fixes arbitrarily long initial
intervals of the stroboscopic trace sufficiently far west.

Each ray complements after P strobes, and has period 2P. During an
active transfer, the raw bit tells the direction. Its XOR with the
next strobe is the zero flag. `Window.test` proves this on every
decrement test. The number k of remaining holds until the next
toggle and a unary word on deeper rays recover the label and both
registers. The unary word is read at the coming empty-Y test, k+P
strobes ahead going out, or k strobes ahead returning. The same
physical word serves both legs. `Window.readback` proves the decoder.

At the start of a new round the total after the two increments will
be n. The observer needs a high run with 2n+2 holds followed by a
fall. Such a run is available at some deeper ray by the quiet-tail
property and complementation. Adjust the wait by multiples of 2P.
Successive deeper rays complement at successive doubled periods, so
these adjustments reserve exactly n ones and a zero at the future
empty-Y test. `Field.raise` proves existence with a positive wait of
at most 2P times 2^(n+1) strobes at the selected level h. This is a
bound conditional on h.

Regular steps use one strobe. Empty X writes a zero to the active
ray. After P−2n strobes the same ray starts the return with this
value and exactly 2n holds. Empty Y writes a one, reads the current
unary word and allows a fresh gate with total n+2. The observer
chooses a qualifying gate by search. No cell is edited or reloaded
on the ordinary orbit.

`Ready.law` and `Walk.law` prove that every admitted route and every
concatenation execute the specified source transitions. `unbounded`
fixes the first gate once. For every a ≥ 0 it gives a physical walk
through both empty-register tests at total n = i+j+2+2a. The readouts
are exactly (drain, 0, n) and (back1, n, 0), with the raw flag high.
`physical` translates the strobe count back to the installed orbit.
`simulation`, `valid`, `correct` and `even` link the source machine
and the stationary detector using the repository simulation relation.

## Reproduce

```sh
lake build Rule30.DoubleLiveLadderFirst
python3 -m unittest tests.python.double.test_double_live_ladder
python3 -m research double_live_ladder 1 0 --rounds 3
```

The Python replay samples the fixed stage on a complete light cone.
For the moving stage it constructs exact periodic columns westward
from the blank right half. In this frame a bit updates by XOR with
the OR of its two eastern neighbors. The parity of this input over
their common period determines whether the new column doubles the
period. This permits long waits without iterating every intermediate
row. `--max-level` limits memory, with default 25. The executable
raises an error if it cannot find a gate within this cap. The proof
has no such cap.

On input (1, 0) the fixed handoff is at tick 315. The subsequent
observed turns are as follows.

| Total | Ray level | Empty X tick | Empty Y tick |
| ---: | ---: | ---: | ---: |
| 3 | 6 | 274975 | 294815 |
| 5 | 12 | 110341405 | 111611165 |
| 7 | 17 | 8846270675 | 8886902995 |

Tests compare Lean encoding residues, full physical light cones,
ordinary source execution and an independent single-tick update
through the first moving return. A separate intervention in that
test flips the freshly written direction bit and checks its changed
value at return while all higher bits agree.
