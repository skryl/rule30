# A stationary pulse at the next two-counter event

The [expanding machine](../expand/README.md) represents counters X and Y
by N = 2^X 3^Y 5^k. On a single Rule 30 installation, one fixed
202-site word fires exactly once. For any positive N and instruction,
its time is

```
190098 × (new N − N).
```

A halt reports immediately. Every other instruction chooses the time
from the following table. The same word is checked on every tick,
including all ticks after the program finishes.

| Instruction | Short delay | Long delay | Condition for short |
| --- | ---: | ---: | --- |
| Double | | 190098 N | Never |
| Try 3/2 | 95049 N | 190098 N | N divisible by 2 |
| Try 5/3 | 126732 N | 190098 N | N divisible by 3 |

The encoder takes the untested magnitude and the operation. It cuts
a fixed periodic command strip to a length linear in N. Neither the
successor magnitude nor the divisibility verdict is an input. The
event word reports a date. Feeding this date into a new instruction
and regenerating the required strip remain open. A [full instruction
record](../expand_signal_record/README.md) now puts the next label and both
counter values in the same date and restores the selected bit.

## Run it

```sh
lake build Rule30.TwoExpandSignalEdit
python -m unittest tests.python.two.test_two_expand_signal
python -m research two_expand_signal triple 3
```

For N = 3 the pulse occurs at tick 380196. The inferred new
magnitude is 5. Switching a single physical cell at tick 379842
changes the pulse to tick 570294.

The executable checks all 202 sites on every command tick. It uses
a 384-site western prefix computed from the next three commands and
carries the actual 13-bit return word. The `raw` function instead
evolves an entire light cone in one pass. The tests compare both on
short programs and compare all 27 prefixes against the Lean literals.

## Register and detector

At a command boundary the bit is at site 1. The [returning register](../../../Rule30/ReturnProgram.lean)
makes an excursion and comes back to site 1 on each command.

| Letter | Effect | Ticks |
| --- | --- | ---: |
| H | Hold | 179 |
| F | Flip | 177 |
| S | Set to true | 177 |

Read [the detector](../../../Rule30/TwoExpandSignalAlarm.lean) on sites
−200 through 1. It fires at a boundary exactly when the current
letter is F, the next letter is H and the register is high. It
stays silent between boundaries.

The [prefix checker](../../../Rule30/TwoExpandSignalCheck.lean) verifies the
western controller against the inverse Rule 30 code by advancing
each proposed prefix. [All 27 cases](../../../Rule30/TwoExpandSignalWords.lean)
are kernel checked. After t ticks of a command, only western indices
i with t ≤ i ≤ 200 are needed to rule out a hit. Their entire past
lies in the verified 384 bits. This argument is independent of the
unknown eastern data. The last two H commands and the permanent
[periodic state](../../../Rule30/TwoExpandSignalEnd.lean) have separate
silence proofs.

## How the physical choice works

The register starts high. Put L = 537N for double or try 3/2, and
L = 716N for try 5/3. Use the first L−1 letters of the appropriate
infinite repetition, then one F.

| Operation | Repeated letters | Bit after L commands |
| --- | --- | --- |
| Double | S | False |
| Try 3/2 | F | N even |
| Try 5/3 | SFS | 3 divides N |

In the third row the bit before the last F is low just when the
prefix length is 2 modulo 3. Since 716 is coprime to 3, this is
equivalent to 3 dividing N. The arithmetic proofs are
[by_two and by_three](../../../Rule30/TwoExpandSignalGain.lean).

Then run F, h copies of H, and 179 copies of F, followed by the two
shutdown holds. Take h = 177(3N−1) for the binary strip and
h = 177(2N−1) for the ternary strip. There are exactly two F-to-H
boundaries. The bit at the second one has been flipped 179 times
since the first. Exactly one fires. The delay between them is
177 × 179 + 179h.

[alternate_date](../../../Rule30/TwoExpandSignalEdit.lean) proves a same-row
intervention for every strip. If the register before the final
strip F is high, change site −3 from one to zero at that boundary.
Otherwise do it one command earlier. This replaces one F by S,
leaves all other sites untouched and interchanges the two possible
dates. All subsequent ticks obey the original Rule 30 rule.

## Verified interface

Use the namespace `Rule30.Two.Expand.Signal`.

* [trace](../../../Rule30/TwoExpandSignalTrace.lean) handles every finite
  command sequence, with both possible incoming bit values.
* [event](../../../Rule30/TwoExpandSignalGain.lean) gives the exact delay
  for every order, source label and positive magnitude.
* [exact_time](../../../Rule30/TwoExpandSignalSeed.lean) supplies the binary
  installation with N equal to the input length plus one. Both tails
  are fixed, with period 816 to the west and zeros to the east.
  For T command ticks including shutdown the patch uses 309 + 144T
  sites. The Python light-cone replay only needs a prefix of this patch.

The [programmed flights](../expand_flight/README.md) transport a bit along
three distinct paths. This separate construction implements the
choice of event time at one station. Neither result gives a closed
loop with a growing physical register.
