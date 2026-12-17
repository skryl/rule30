# Two chances per cycle to wake a Canal station

The fourth eastern cell of a stationary receiver can deliver a low
after any number of quiet cycles. This is an exact criterion on complete
Rule 30 orbits. It gives an input for a source that can preserve the
quiet cycles until its event.

Start with the Canal background at phase 11 through site 0. Put
`01101000` at sites 1 through 8 in increasing order. Every site
from 9 onward is free.

| First qualifying low at site 4 | First 01 at sites 0, 1 | First missed high at site 0 |
| --- | --- | --- |
| Tick `13j+4` | `13j+13` | `13j+14` |
| Tick `13j+10` | `13j+13` | `13j+14` |
| Never | Never | Never |

These two sampling times describe when a source can affect the station.
The receiver compares site 0 with its value 13 ticks earlier **on every
tick**. It needs no external clock phase. The first disagreement is
always a high becoming a low. Before the first qualifying low, all more
westerly stations remain dark too.

## Ordinary examples and a causal test

Use the following finite words beginning at site 1, low bit first,
with a zero tail. All include the eight prescribed cells.

| Word | First qualifying low | First 01 | First missed high |
| --- | ---: | ---: | ---: |
| `0x1316` | 30 | 39 | 40 |
| `0xf316` | 36 | 39 | 40 |
| `0x1216` or `0xf216` | Never | Never | Never |

The last two examples clear site 9 at initialization. In a separate
diagnostic on the first row, change only site 4 from low to high at
tick 30. The resulting row keeps the station and every station farther
west quiet forever. This intervention is a comparison experiment. The
two-slot theorem concerns unedited orbits.

For arbitrarily late examples, put the [one-bit sender](../overview/README.md)
`7+13m` links east, at phase 4. A low at its contact gives the first
01 at the receiver at tick `975+1677m`. Site 4 has its first qualifying
low either 3 or 9 ticks earlier. A high input rules out qualifying
lows forever. In this family the travel distance is prepared at startup.

## What remains

The theorem has no time limit on the first qualifying low. The examples
do choose their timing through finite seeds or distance. A general
cyclic tag implementation still has to keep site 4 high at both slots
on every ordinary cycle, then generate a qualifying low on completion.
An isolated diagnostic flip gives no such source invariant.

## Verification

The [table](../../../Rule30/CouplerWakeTable.lean) covers 1,474 possible
phase and prefix combinations, starting with every completion of the
eight known cells through site 13. On each ordinary tick both possible
values of site 14 give another admitted combination. At the first
qualified low the remaining cone forces the contact without further
input. The Lean kernel checks the transitions. [Wake](../../../Rule30/CouplerWake.lean)
connects them to full rows. [WakeClock](../../../Rule30/CouplerWakeClock.lean)
proves the all-time equivalence `Rule30.Coupler.Wake.Ready.correct`.
[WakeExamples](../../../Rule30/CouplerWakeExamples.lean) proves the family
with unbounded delay. [WakeVeto](../../../Rule30/CouplerWakeVeto.lean) proves
the finite seed claims and infinite silence after the diagnostic.

```sh
lake build Rule30.CouplerWakeVeto
python3 -m research coupler_wake
python3 -m unittest discover -s tests -p 'test_coupler*.py'
```
