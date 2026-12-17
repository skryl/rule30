# A signed up/down counter with a stationary zero signal

One raw bit chooses the direction of a signed counter. Each operation
lasts 310 Rule 30 ticks and preserves that bit. The same literal word
**11010101000** at physical sites **−7 through 3** reports zero in both
directions, only at zero, including the initialization tick. Evolution
continues across zero. Both positive and negative values are unbounded.

At zero, changing the direction changes only site 7 of the initial row.
At every odd return that choice gives opposite second digits. The low
two digits are raw cells. A third digit uses a polarity correction.
Any requested number of higher digits is recoverable from a finite
list of raw cells or from one physical column per operation.

The direction is fixed at initialization. Each direction and auxiliary
mode has its own orbit. An arbitrary initial value selects an offset on
that orbit. In particular the time of a zero crossing is computable
from the input. This machine leaves open changing direction in response
to a computed result, branching on zero, and independent operations on
multiple unbounded registers.

## What one operation does

Ray j means physical site j + t after t ticks. Read A, B, C, D, E, F
on adjacent rays 8, 7, 6, 5, 4, 3. A starts at one. B selects counting
up (1) or down (0), and E is an independent mode. All five bits B
through F may start independently. The local law permits **any** cells
on rays 2 and below, beside the common periodic program on rays 9 and
above. Write K for the equality test [B = C].

| Ticks | A | B | C | D | E | F |
| ---: | --- | --- | --- | --- | --- | --- |
| 0 | 1 | B | C | D | E | F |
| 2 | 1 | B | C | D XOR K | E XOR [D = C] | F XOR ([E = D] AND (B OR C)) |
| 4 | 0 | B | C | D | E XOR K | F XOR (if B then NOT D else C AND D) |
| 310 | 1 | B | NOT C | D XOR K | E | F XOR H |

Thus the temporary D result at tick 2 survives in the next operation's
D, even though the original operand is restored at tick 4. Each
operation uses the updated data. The entire periodic program recurs.
The counter value C + 2D moves by +1 or −1 modulo four.

The next digit equals F XOR P. These are the raw F toggle and the
polarity correction.

| B | E | H | P |
| --- | --- | --- | --- |
| 0 | 0 | NOT C OR D | NOT C AND D |
| 0 | 1 | C AND NOT D | C OR D |
| 1 | 0 | NOT C AND D | C AND D |
| 1 | 1 | C OR D | NOT C AND D |

Two comparisons help interpret this operation.

* On ordinary runs differing only at B, C and E always agree at the
  310-tick boundaries. D differs exactly at odd returns. This holds for
  arbitrary initial values of all the cells on the data side.
* In a separate diagnostic experiment, flipping D alone at tick 2
  changes E at tick 4. It also changes F at tick 4 exactly when B OR C
  is true. D remains opposite at every later return and the clock
  continues to run. The counter itself makes no interventions.

## A finite patch for every signed input

Encode the direction B, mode E, sign and little-endian magnitude of Y.
The machine updates Y by +1 when B is one and by −1 when B is zero.
Let z be Y when counting up and −Y when counting down. Every operation
increases z by one.

Define a sequence of columns of width w by taking the current c, then
replacing (c, d) with

    (rotateRight(c, 1) XOR (c OR d), c).

The rank-zero row has two periodic tails and a small fixed patch.

* At site −i for i ≥ 0 use bit zero of column i starting at
  (0x1ff7f, 0) with width 18. Columns from index 40 repeat after
  1,962 sites. The fixed station alternates an eight-tick processor
  with a ten-tick processor.
* Put **000E00B1** at sites 1 through 8.
* At site j ≥ 9 use bit six of column (31 − j) modulo 155 starting
  at (511, 341) with width ten. This is a translated portion of the
  [ten-tick rail](../../../Rule30/QuickDecade.lean).

For z ≥ 0 start at the row reached after 310z ticks. For z < 0 prepare
the earlier row by a right-to-left inverse sweep on the moving rays.
At each reversed tick the adjacent two right bits come from the
periodic rail. Each successive bit is its later value XOR the OR of
the two already reconstructed bits immediately to its right. The
left tail synchronizes within 38 columns. A spatial shift by 218
sites changes its clock phase by ten. The encoder uses these facts
to align both periods.

The finite patch runs from 1 + 310z + L through 8 + 310z, where

    L = −40 − 1182z      for z ≥ 0
    L = −40 + 67488z     for z < 0.

The negative-input bound is conservative. Both periods start in
fixed phases immediately outside the patch. The whole row after an
operation is exactly the encoding for the next signed value.

## Why the zero signal is exact

From an installed value the detector fires at tick t exactly when
310z + t = 0. For example counting down from 3, the detector fires
once at tick 930. Counting up from 3, it stays silent forever.

At rank zero the marker is present by construction. For positive time
its first eight bits require phase 0 or 10 of the stationary clock.
At phase 10 the following three sites cannot be 000. At every later
phase 0 the first two positive sites have reset to 11. At least
16 ticks before rank zero the entire test window lies inside the
right periodic region, which excludes the word. An exact inverse
check handles the intervening 15 ticks.

## Raw memory at unbounded depth

Compare rank zero with its moving frame after 310 × 2ⁱ ticks. Define
rᵢ to be the rightmost differing ray. The left clock cannot match
after such a shift. A kernel check of the 36 possible residues modulo
1,962 locates a difference at one of six candidate sites. The
rightmost difference persists on its ray at any later time, and
doubling the comparison interval cancels that difference. Hence

    −310 × 2ⁱ − 5 ≤ rᵢ ≤ 6 − i
    rᵢ₊₁ < rᵢ.

Changing the signed value by 2ⁱ flips rᵢ and preserves all rays
strictly to its right. This also holds before the zero crossing.
Thus the first w readings uniquely determine Y modulo 2ʷ. The decoder
starts at residue zero and adds 2ⁱ when its prediction for reading i
differs from the observation. Calibration uses only forward runs.

The same algorithm works on a second set of readings. At an operation
starting at tick t, record one column at physical site 310z + t + 8
at delays 8 − rᵢ. The column is fixed during that read. It advances
by 310 sites between operations. Larger widths can require samples
after subsequent operations have started. These arbitrary-width
decoders are external observations. The six-cell update above runs
independently of them.

## Reproduction

```sh
make orbit_fast preload_fast
python3 -m research compass_duplex 3 --direction 0 --width 8
python3 -m research compass_duplex -3 --direction 1 --mode 1
python3 -m unittest discover -s tests -p test_compass_duplex.py
lake build Rule30.CompassDuplexFeedback
```

The Python tests compare complete patch transitions at both signs,
check all raw gate inputs, reverse and forward encoders, both
directions, the two reading methods and every marker observation
on the tested runs. The statements for arbitrary depth, time and
signed value are Lean theorems. Names below are relative to
`Rule30.Rotor.Front.Pair.Compass.Duplex`.

| Source | Results |
| --- | --- |
| [Rail](../../../Rule30/CompassDuplexRail.lean), [Gate](../../../Rule30/CompassDuplexGate.lean) | `rail.evolve`, `Port.run`, `Armed.transaction` |
| [Clock](../../../Rule30/CompassDuplexClock.lean), [Engine](../../../Rule30/CompassDuplexEngine.lean), [Start](../../../Rule30/CompassDuplexStart.lean) | `Clock.skew`, `Clock.Starts.fixed`, `Port.digit`, `seed.turn`, `Armed.compare` |
| [Inverse](../../../Rule30/CompassDuplexInverse.lean), [Pages](../../../Rule30/CompassDuplexPages.lean), [Alarm](../../../Rule30/CompassDuplexAlarm.lean) | `Clock.locked`, `page.west`, `world.after`, `alarm.exact` |
| [Counter](../../../Rule30/CompassDuplexCounter.lean), [Encoding](../../../Rule30/CompassDuplexEncoding.lean) | `read`, `operation`, `zero`, `prepare`, `simulates`, `halts` |
| [Carry](../../../Rule30/CompassDuplexCarry.lean), [Read](../../../Rule30/CompassDuplexRead.lean) | `jump`, `grows`, `far`, `memory.jump`, `bit.forward`, `capture.read` |
| [Feedback](../../../Rule30/CompassDuplexFeedback.lean) | `Armed.diagnostic` |
