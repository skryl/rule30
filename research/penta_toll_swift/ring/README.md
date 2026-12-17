# A two-bit return and a timing-only halt report

[Ring.autonomous](../../../Rule30/PentaTollSwiftRingResult.lean) proves a bounded
FIFO on **one unmodified Rule 30 orbit**, starting from a common
finite installation. The read and write contacts are ordinary cells.
A stationary reader at site −5,590 reports when two equal pulses are
69,537 ticks apart. All four inputs give exactly two pulses per eight
turns. The shorter gap distinguishes the two accepting inputs.

## Inputs and timing

Choose independent bits A and B. The initial row is fixed through
site 207. At sites 208 through 219 put `111111111100` if B is low,
or `011001101000` if B is high. Put A at site 220. The five differing
sites for B are 208, 211, 212, 215 and 217. [The entry proof](../../../Rule30/PentaTollSwiftRingEntry.lean)
works with any exterior beyond site 220. [The finite encoding](../../../Rule30/PentaTollSwiftRingSetup.lean)
takes an arbitrary fixed right period and uses the same western
period and stock on every input. It proves the two literal words
by kernel computation.

After 344 ticks there is an ordinary Toll packet at sites 0 through 7.
A turn lasts P = 69,537 ticks. A [fixed eight-turn program](../../../Rule30/PentaTollSwiftRing.lean)
permutes the two stored bits, using their packet address to schedule
pulses. At turn k the pulse, when present, starts at
11,579 + P k. The same 39 samples of site −5,590 recognize every
pulse. A spatial plate at −23,669 sees exactly the same starts.
[The alarm proof](../../../Rule30/PentaTollSwiftRingAlarm.lean) covers all
ticks including startup. If the turn clock is known, site −5,590
alone is low at 11,905 + P k exactly on pulse turns.

| A | B | Pulse turns modulo 8 | Shorter gap | First report start |
|---|---|---|---|---|
| 0 | 0 | 4, 6 | 2P | none |
| 0 | 1 | 1, 2 | P | 81,116 |
| 1 | 0 | 0, 7 | P from 7 to 8 | 498,338 |
| 1 | 1 | 3, 5 | 2P | none |

The reader tests the same pulse predicate at t and t + P for every t.
It needs no initial phase. A report is dated by its first pulse,
so the reader confirms it after seeing the second. A positive pair
recurs every eight turns.

[Ring.halting](../../../Rule30/PentaTollSwiftRingSource.lean) relates this test
to termination of the fixed CM2 program
`[decX 4, decY 5, incX, decX 2, decY 2]` from PC 0.
Use A = [X > 0] and B = [Y > 0] as separate inputs. A decrement
jumps on a positive counter and falls through on zero. The two tests
reach missing instruction 5 exactly when one counter is positive.
Otherwise the machine loops between instructions 2 and 3. This
program needs only the two zero flags. The installation does not
encode the magnitudes of general counters.

## Queue on the same orbit

Take two turns per slot. At the start of each slot site 4 holds the
head. Read site −1 at offsets 5, 8 and 69,545 within the slot, as
in [Swift](../overview/README.md). Only designated contacts enqueue a
bit, including a low bit. Other taps are always low.

| Slot modulo 4 | Head | Designated tap indices modulo 12 | Pending after the slot |
|---|---|---|---|
| 0 | A | 0, 1, 2 | B A A A |
| 1 | B | 5 | A A A B |
| 2 | A | none | A A B |
| 3 | A | none | A B |

For every j, [Input.returnBit](../../../Rule30/PentaTollSwiftRingWire.lean)
equates the head in slot j + 2 to the j-th designated contact.
These contacts are strictly ordered and strictly precede the reads.
[Input.fifo](../../../Rule30/PentaTollSwiftRingOrder.lean) also proves the
labeled FIFO law at every prefix after deleting all low bits.

The protected packet retains both independent bits. The queue can
hold four logical symbols because three are copies of A. The proof
establishes matching later reads on each real orbit. It makes no
claim that editing an individual tap would change a later read.
The [unbounded return requirement](../nine/README.md) remains
open.

## Finite replay

```sh
make all
python3 -m research penta_toll_swift_ring --turns 10 --east 1010
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_ring.py' -v
```

The script constructs the relevant finite western interval by
inversion, then follows an ordinary Rule 30 orbit with no edits.
It checks packets, the three taps, spatial plates and every start
in the available sensor column. Over ten turns the inputs 00, 01,
10 and 11 give incoming words `00000`, `01000`, `10111` and
`11111` respectively. The tests use another eastern tail and reach
the first four returns, including the second B. The finite runs
avoid expanding the large period bound in the existence proof.
