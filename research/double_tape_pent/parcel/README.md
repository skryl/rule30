# Twelve literals per stationary pass

[Tempo](../tempo/README.md) lets a physical return announce
its purpose by the number of commands it consumed. Parcel uses
two costs to execute raw Barrington literals and report exactly
once per stage.

| Pass | Literal count | Command count | Duration | Report delay |
| --- | ---: | ---: | ---: | ---: |
| Full | 12 | 38 | 8610 | 1482 |
| Stage end | 0 to 11 | 35 | 8391 | 1443 |

A stage of length `L` uses `floor(L/12)` full passes and one
stage-end pass. Each full group of twelve takes 8610 Rule 30 ticks
instead of twelve separate 6201-tick passes. A stage ending on a
block boundary still has one stage-end pass.

## What happens to the bits

Each literal uses three 13-tick turns. At the end of the block
the station expects a packet rotated forward by two. Given `t`
remaining command positions, execute `(42−t) mod 5` copies of
key 3, each advancing three states in two turns. Fill the remaining
positions with one-state rotations. This realizes the required
shift for all thirteen possible block lengths. The padding depends
only on the length. All literals are present separately on the tape.

For zero-based literal index `i` in the stage, put `r = i mod 12`.
Its actual value appears at site `−249−18r` at stage-relative time
`8610 floor(i/12)+533+39r`. The verdict is read by one stationary
4450-cell word beginning at site −5054. The detector fires for
label zero on a stage-end pass exactly when the request is met.

A second experiment toggles a single pin at its live instant.
The remaining queries still run and the complete unread tape is
restored at the pass boundary. Every return retains its original
date and cost. If the packet entering that literal is 4, its
two alternatives both give 2. Otherwise they differ. All subsequent
literal operations are permutations, so this one change affects
every later return label. The all-time coupling theorem covers
all 205 stationary detectors on the infinite input. No edits
are required for the autonomous computation.

## Two-counter programs

The Barrington target cycle b sends packet 3 to 0. It matches
the existing one-cell request at site −2, so neither a setup word
nor the former pair of high delimiter literals is needed.

* The dimension-independent compiler interleaves all table sizes.
  After `n` stages the duration is at most
  `8610 floor(n²/12) + 8391 n` ticks. Every table and initial pair
  uses the same literal coordinates, patch length and report dates
  for a given horizon.
* The local compiler fixes the number of labels and entry. It gives
  one report per source horizon from zero onwards. A true request
  reports exactly at those horizons by which the machine has halted.
  A false request reports at the earlier horizons.

Both compilers have an unbounded halting equivalence on an infinite
western input. Every bounded question has a finite patch with common
period-101 stock on the left and zero on the right. The infinite
input still encodes instance-dependent literals arbitrarily far
west. A finite arbitrary-horizon program does not establish
unbounded universality from a single finite patch.

## Replay

```sh
lake build Rule30.DoubleTapePentParcelPair
python -m unittest discover -s tests -p test_double_tape_pent_parcel.py
python -m research double_tape_pent_parcel
python -m research double_tape_pent_parcel --dec-x 0
python -m research double_tape_pent_parcel --dec-x 1
```

The last two commands replay a two-label program. The first
instruction decrements X and returns to itself if X is positive.
On zero it advances to HALT. Each execution uses two stages, with
5 and 350 verified pins, and one 2,718,163-cell patch. The ordinary
orbit returns to the station after 266472 ticks. Scanning all five
cost-35 words at every tick from 0 through 266876 gives

| Initial X | Tick 1443 | Tick 259524 |
| ---: | ---: | ---: |
| 0 | 4 | 0 |
| 1 | 4 | 4 |

The zero label at tick 259524 is the sole hit of the requested
word across the two runs. The detailed replay takes longer than
the unit tests and uses the native orbit and preload backends.

## Lean results

The namespace is `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel`.

* `events` and `finite_events` characterize every reported label
  for arbitrary sequences of finite words.
* `stage_pin`, `finite_pin` and `literal` locate the raw queries.
  `switch`, `persists`, `coupled` and `live_report` cover intervention.
* `exact_time`, `eventually`, `finite_halts` and `budget` give the
  uniform two-counter laws. `physical` and `geometry` certify the
  common finite exterior and exact patch size.
* `Local.exact_time`, `Local.eventually`, `Local.finite_halts`,
  `Local.command` and `Local.budget` give the fixed-entry version.
