# Six ordinary cells, one repeating alarm

Six independent cells select the six X/Y records of a Bobbin input.
Append one literal zero. A single shared Rule 30 control separates
all 64 possibilities. The 23 inputs that exhaust their source queue
produce a repeated alarm. The 41 nonempty cases never do.

| Front to back | First | Second | Third | Fourth | Fifth | Sixth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial site | 666 | 667 | 663 | 660 | 661 | 658 |

A zero selects X = `01000` and a one selects Y = `00100`.
All other sites can be identical. Both periodic exteriors are fixed
across the 64 cases. No input-dependent control or edit is used.

## From six bits to one column

* **Tick 679.** Site +472 already equals the source exhaustion
  predicate. This is a direct sample. Equality alone does not
  establish that changing that particular cell will affect a later
  signal.
* **Tick 1,408.** A moving packet at +170 carries the same answer.
  Its shell is Holly Four phase 4 for exhaustion or phase 12 for
  survival. Site +188 gives the answer as a single bit.
* **Tick 1,851.** Lift transfers the packet to stationary phase 5
  or 1. A single repeating spin command keeps phase 5 fixed and
  moves the other case around an eleven-phase cycle.
* **Tick 3,966 and every 20,569 ticks thereafter.** A single raw
  cell at −884 reproduces the answer.

To listen without knowing the tick, slide one **17-sample temporal
pattern** along column −884. Look for `0111001` followed by highs
at offsets 417, 816, 1,207, 1,603, 1,997, 2,394, 2,787, 3,183,
3,577 and 3,973 from the start of that word. Successful windows
start at `3960 + 20569k` on exactly the 23 exhausting inputs.
The first match can be confirmed at tick 7,933. A protected blank
interval rules out even the startup windows. Any finite number of
missed complete windows leaves more to come.

## What is encoded

This is a fixed six-record classifier. The physical control was
found by searching for prefixes which merge cases that have the
same eventual answer. The [44-phase carrier](../holly_forty_four/README.md)
provided the intermediate states for the search. Three special
24-cell commands interleaved with 18, 34 and 16 ordinary carrier
steps, then a ten-command transfer, give the short moving circuit.
The certificate checks its whole 1,408-tick light cone directly.
A 952-cell input block includes the fixed eastern guard. Cells
farther east can be arbitrary.

There is no layer-dependent decoder in the alarm. The classifier
preserves only eventual exhaustion. It does not reproduce the
individual halt dates, queue contents or an unbounded execution.
The [five-input version](../holly_apex_quint/README.md) also
distinguishes four groups of halt dates.

## Verification

* [Bobbin source](../../../Rule30/HiddenTileHollyApexSextetTimes.lean)
  proves exact first times for the 23 finite cases and a permanent
  open set or cycle for the rest.
* [Guarded transfer](../../../Rule30/HiddenTileHollyApexSextetGuard.lean)
  and [physical classifier](../../../Rule30/HiddenTileHollyApexSextetCode.lean)
  check the common western continuation and the two shells.
* [Orbit](../../../Rule30/HiddenTileHollyApexSextetRun.lean),
  [alarm](../../../Rule30/HiddenTileHollyApexSextetAlarm.lean) and the
  [`Sextet.intrinsic` theorem](../../../Rule30/HiddenTileHollyApexSextetPeriod.lean)
  prove the local signal and common periodic exteriors.
* The [replay](hidden_tile_holly_apex_sextet.py) constructs the
  western control independently of the six inputs. The extended
  test samples four visits for each of the 64 raw trajectories.

```sh
lake build Rule30.HiddenTileHollyApexSextetPeriod
make preload_fast orbit_fast
APEX_SEXTET_FULL=1 python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_sextet.py'
```
