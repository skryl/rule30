# The early-warning oscillator never recovers

The [early warning](../free_lead/README.md) at **site 20 alone**
marks a permanent loss of period eleven. Its waiting rhythm is
`11110110011`, repeated from tick zero. The first occurrence of
either word below ends at the first deviation.

| First word ending at site 20 | Site 3 report | Window beginning on or after the warning |
| --- | --- | --- |
| `11100` | 27 ticks later | Every 80 samples contain a disagreement 11 ticks apart |
| `01101` | 35 ticks later | Every 88 samples contain a disagreement 11 ticks apart |

From five ticks after the site 3 report, **58 samples suffice**
in both cases. No later shift of the phase can restore period
eleven. These bounds concern period eleven. Other eventual
periods have not been excluded here.

This holds for every [primed input](../free/README.md), with
the western field fixed and the ordinary `0xa5a8e` at sites
1 through 20. No condition is imposed on any higher site.
If there is no warning, site 20 continues its original rhythm
forever. It loses period eleven exactly when site 3 does.

On `0x21a5a8e`, the first 123 trials miss and the first warning
ends at tick 1358. In a replay through tick 1759 the longest
period-eleven stretch starting at or after that warning has
20 samples. The finite replay illustrates the all-time theorem.

## A local obstruction for arbitrary Rule 30 rows

Suppose the first 48 samples at site 2 follow the repeated word
`01011111111` in chronological order. Then the same 48 samples
at site 20 **cannot** have period eleven. This statement is
independent of any preparation, trial or mark. It holds on every
row satisfying just the indicated site 2 condition.

Here is the finite check behind the obstruction.

1. Suppose site 20 were periodic on that interval. Write down
   its eleven phase bits and also record the site 21 bit whenever
   site 20 is zero during the first 17 ticks. A high at site 21
   persists across consecutive zeros at site 20.
2. The first six phases need two copies of the eastern bit.
   Split them into two blocks of three phases. Each admits
   63 possibilities. The remaining five phases have one copy
   each and admit 144 possibilities. Together these give
   **571,536** candidates. The list includes combinations across
   block boundaries that may be impossible.
3. The Rule 30 equation determines site 19 from the two known
   columns. Repeated use of the same equation toward the west
   reconstructs all the initial cells through site 3.
4. Evolve the finite interval between site 2 and site 20,
   checking the presumed periodic column. A one at site 20
   fixes its next value using only site 19. If site 20 is
   zero twice in succession and site 19 is initially one,
   site 21 must have been one and stays one for the next
   step. This fixes a further value at site 20.
5. After 45 checks only four candidates remain. The next check
   eliminates all four.

The Lean proof evaluates 9,072 candidates together in the bits
of a natural number. It proves that an actual orbit would have
to occupy one such bit and survive all checks. The numerical
claims about this circuit are checked in the Lean kernel.

## Return to the oscillator

Fifteen ticks after the five-cell trial succeeds, site 2 starts
the periodic drive required above. This is five ticks after
the site 3 report. Any window of 58 samples from then on
contains a complete 48-sample window in the required phase.
From the earlier site 20 warning to the onset of this drive
takes 32 or 40 ticks. Adding 48 gives the two bounds in the
table.

The Lean entry point is
[QuickStopFreeTwentyResult.lean](../../../Rule30/QuickStopFreeTwentyResult.lean).
In `Rule30.Quick.Stop.Free.Port.Lag20`, `obstruction` and
`mismatch` give the local result. Theorems `after`, `downstream`,
`ahead` and `equivalent` apply it to actual oscillator trajectories.

```sh
python -m research quick_stop_free_twenty --validate
python -m research quick_stop_free_twenty --seed 0x8a5a8e
python -m research quick_stop_free_twenty --neutral
python -m unittest discover -s tests -p 'test_quick_stop_free_twenty.py'
```
