# Two signed counters and a programmable clock

[Rule30/DoubleCounter.lean](../../../Rule30/DoubleCounter.lean) gives a full-row return
and two exact detectors. The input is a 16-bit mask `m`, a phase `A` modulo
16 and two independently specified integers `B,C`. Every 64 ticks the
same encoding returns with the following simultaneous updates.

```
A' = (A - 1) mod 16
B' = B - [A != 0]
C' = C - ((B mod 2) XOR m[A])
```

Run `python -m research double_counter 2 3 2 --mask 0x64e5 --rounds 8 --edit` from
the repository root. The script checks a full-row return and decodes the
input, then replays an uninterrupted orbit. The edits are separate runs.

* [DOUBLE_PORT.md](../port/README.md) describes the moving controller. Its
  28 cells evolve under Rule 30 and expose the parity bits. The table is
  also stored in the initial row.
* [DOUBLE_COMPARE.md](../compare/README.md) describes the comparison programs,
  their exceptions and the limit of what can be read from the controller.
* At command dates a marker at sites 0 through 8 signals at least one
  zero. Sites 9 and 10 are active-low reports. Site 9 one tick later
  is low exactly for a joint zero **given the marker**. The temporal
  decoder uses a separate 64-tick warmup. At site 0, in chronological
  order, `010110001`, `001101001`, `011101001` report B, C, both.
  The joint case alone needs just `11?01?01` in the last eight samples.

The zero reports are compiled into a finite region using the exact
drift of the counters over 32 commands. They can drive physical gates,
but they do not choose the next counter instruction. The alarm is
decidable. A general zero-dependent loop remains open.

## Related two-counter machines

| Construction | What it adds | Limit |
| --- | --- | --- |
| [Unary](../../two/unary/README.md) | Two raw test bits at one site, exact local halt, physical controls tested independently | Both inputs are consumed |
| [Relay](../../double_relay/overview/README.md) | The first zero-dependent debit controls the next zero test | Two related input families |
| [Tape](../../double_tape/overview/README.md) | Two spatial magnitudes, one-cell writes and a live zero controlling a gate | Finite transfer before depletion |
| [Growing transfer](../../compass_growth/counter/README.md) | Repeated transfers and increments, one orbit enumerates all pairs | Moving reader |
| [Depth](../depth/README.md) | Exact signed readback from a whole moving finite patch | Unbounded read footprint |

## Two live bits of each register

```
python -m research double_counter 9 5 2 --wide --rounds 8 --edit
python tests/double_counter_sweep.py
```

The [wide port](../../../Rule30/DoublePortWideCommand.lean) is a 30-cell word
followed by blank cells. At a given table, two words are equal exactly
when their phases, B modulo 4 and C modulo 4 agree. The upper 28 cells
are the earlier port. The lower two rays carry the second digits.

| Bit | Read relative to the left end of the moving port | Latest tick |
| --- | --- | ---: |
| B mod 2 | ray 3 | 0 |
| C mod 2 | ray 2 | 8 |
| floor(B/2) mod 2 | ray 1 | 46 |
| floor(C/2) mod 2 | XOR of rays 0 and 1 at two selected times | 39 |

Ray `i` at tick `t` means site `j+i+t` if the port began at `j`.
Only the table and phase choose the sample times. The arithmetic uses
Euclidean residues even for negative registers. The next high bit is
the old one XOR the borrow, where a borrow needs a debit and an even
old value. [The full launch theorem](../../../Rule30/DoubleWideEncoding.lean)
applies at every instruction of one unmodified orbit.

The wide controller has a 4,096-tick return. Its prefix length is
142 instead of 128, so start its sweep at 4,096 − 80 − 14 = 4,002.
Each field is sixteen ticks earlier relative to the first report.
For first active command `f` the rightmost cell is at `251−64f`
instead of `235−64f`. This distinguishes the two stored layouts.
Both use the same finite input language and fixed tails. The decoder
first recovers the table and phase, then locates any B and C zero
dates and reconstructs both signed integers. Its search is bounded by
the patch length divided by 64.

### A false positive to check

In the example above, warm tick 98 and warm tick 384 both end in
`11101001`. Only tick 384 is a joint zero. The [wide decoder](../../../Rule30/DoubleWideShort.lean)
uses six observations spanning nine ticks. Number the newest sample 0
and the oldest 8. Read 8, 7, 6, 4 and 0. Read 3 if both 7 and 6 are
high, otherwise read 5. These choices can be made in time order.
Accept if 8 is low, 0 and the selected tap are high, and 4 differs
from 6. On acceptance, 7 and 6 give the B and C flags respectively.
The [test](../../../tests/python/double/test_double_wide.py) includes the alias and full
terminal integers computed independently by Lean.

## What a simulation must do

[TwoMachine](../../../Rule30/TwoMachine.lean) defines independent increments,
decrement-or-branch on either natural register and halt. The nonzero
exit subtracts one. The zero exit preserves both registers. A proof
of `Two.Realizes p d` together with a valid input relation must account
for a positive duration of **every** executed instruction and exclude
all premature appearances of detector `d`. This is a stronger target
than a coincidence program or a sequence of observations at selected
times. Universality additionally needs an effective input encoding and
an appropriate universal source.

## Further checks and instruction programs

* [An equality program](../../two/compare/README.md) realizes both independent
  zero branches, two infinite increment continuations and one fixed
  halt detector. [A separate circuit](../route/README.md) uses a comparison
  as an input to a later physical register operation.
* [The growth program](../../../Rule30/CompassGrowthCounterLoop.lean) implements
  two transfers and an extra increment under a moving observer. A single
  orbit from zero visits every pair of natural registers at both test
  labels. Its program has no halting state.
* [The wide decoder optimum](../../../Rule30/DoubleWideShortSharp.lean) is six
  adaptive queries for both flags in a nine-tick window. Even joint
  zero requires six. A fixed set recovering both flags requires seven.
  These minima concern this trace family and alignment.

### Arbitrary precision

For a modulus M = 4·2^k, start with A = B = 0, choose 0 ≤ C < M and
run for 0 ≤ n < 16M commands. Every phase and pair of residues occurs
**exactly once** across these choices, for every mask. To invert the map,
use the phase to obtain n modulo 16. Each further 16 commands subtracts
15 from B. Since 15 is odd it is invertible modulo M. Solve this
congruence, then use a single signed jump to recover the initial C.

[The proof](../../../Rule30/DoublePortReach.lean) gives formulas, uniqueness and
the exact return period. The Python methods `State.coordinates(k)`
and `State.residue(k)` implement them. [Tests](../../../tests/python/double/test_double_coordinates.py)
check every orbit position at three small widths and inputs of over a
thousand bits.

[The arbitrary-width reader](../../../Rule30/DoublePortLoad.lean) stores its
initial C and table in a finite record below the 30-ray controller.
It can compare a row to its own future to determine carry positions.
[The signed reader](../../../Rule30/DoublePortLive.lean) uses a different record
and reads a whole finite moving patch, with arbitrary left zero padding.
It recovers the table, the exact signed state and both zero flags without
preparing the event dates. The cost is unbounded. The same file proves
that even an adaptive observation restricted to finitely many moving
rays on the zero input cannot implement that joint test.
