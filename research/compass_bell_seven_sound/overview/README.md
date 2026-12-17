# A four-cell oscillator broken by a generated tag head

The detector is the fixed word **0010 at sites −3 through 0**, checked at
every Rule 30 tick including tick zero. Read words west to east. Until
the first phase error, the same four cells follow the cycle

```
1110 0001 1011 1010 0011 0110 0101 1101 1001 0111 1100 1010 0011
```

The pulse 1110 occurs once per cycle. Even cell 0 alone has least
period 13. At the first error the expected 0011 becomes 0010, absent
from the entire ordinary cycle. This is also the first time cell 0
disagrees with its value thirteen ticks earlier. The detector needs
no clock, start signal, history or phase calculation.

## Input

Install `masked n m b` once. The Canal medium has period 533 and extends
indefinitely west through site 533m. Its eastern neighbor starts the
67-bit word `Canal.fuel [b]`, low bit first. Everything farther east is
blank. Clear just site 533n + 253. For n ≥ m this site was already blank.
For n < m it lies in the medium, where this clearance puts the station
at 533n + 246 into the invariant Canal lock 679 at phase 7.

The two-command cyclic tag program `FirstMark.prog` has appendants 1
and 0. Its target is a one at phase 1. It starts at phase 0 on one
symbol b. With b = 1 the first command writes a new one which becomes
the marked head. With b = 0 it drains without a mark. The Queue clock
on the very same physical row certifies the move after 49 four-tick
strobes, including on vetoed positive inputs. On a positive input the
generated tap at 533m + 248 is low at tick 196.

## Exact observations

For **b = 1 and m ≤ n**, set k = m + j. Station j at −533j has its
first error and its first 0010 at tick **1143 + 1677k**. At every other
input every station stays in the ordinary cycle forever. Taking n = m
gives the unguarded equivalence with the generated mark.

For k > 0 the pin four cells east of the station is high at every
preceding 1110. On the final ordinary pulse at tick 1131 + 1677k it is
low, twelve updates before the error. On negative inputs the pin is
high on every pulse. These are observations of a single autonomous
run, with infinitely many distinct stations reached at increasing times
on a positive run.

Two single-cell diagnostics on separate copies show how the signal
travels.

* At tick 196 restore the written tap to high. At the origin the
  ordinary cycle continues in phase forever. Keeping it low preserves
  the run.
* At the final pulse of station j with k > 0 restore only its pin to
  high. This station and **every** station farther west keep cycling
  forever. Keeping the pin low gives the four-cell error in twelve ticks.

The theorem family uses a fixed two-command source and a one-symbol
input. The arbitrarily long wait comes from the transmission distance.
The guard also compares positions by where a static clearance lands.
These results leave arbitrary tag programs, unbounded computation
before a causal mark and repeated use of a broken station open.

## Proofs and replay

The Lean namespace is `Rule30.Watched.Control.Seven.Edge.Sound`.
Import `Rule30.CompassBellApertureSevenSoundWave` for the whole chain.

| Result | Theorems |
| --- | --- |
| Clock and first local error | `fundamental`, `ordinary`, `Break.first`, `Break.lost`, `outcome` |
| Physical source and guarded equivalence | `Socket.reader`, `Socket.generated`, `physicalAlarm` |
| Generated-tap diagnostic | `original`, `noBreak`, `diagnostic` |
| Pulse pin, first request and pin diagnostic | `exactPulse`, `Report.request`, `Report.cause` |
| All stations and downstream cancellation | `wave`, `cascade` |

The auxiliary finite western cutoff in `SoundGate` and `SoundRelay`
gives a separate deadline for the Canal 01 detector. The oscillator
claims above use the single eastern clearance and an intact western
medium.

```sh
python -m research compass_bell_aperture_seven_sound 1
python -m research compass_bell_aperture_seven_sound 1 --guard 0
python -m research compass_bell_aperture_seven_sound 1 --edit-write
python -m research compass_bell_aperture_seven_sound 1 --edit-pin 1
```

The replay evolves packed Rule 30 cells, checking the four-site word,
the earlier value of cell 0 and the pin directly. Its counts include
tick zero and stop at the first error or a finite horizon. In the
first command the first three errors are at 2820, 4497 and 6174. In
the last command only the first station breaks. Permanent exclusion
uses the Lean invariants.
