# A stationary alarm for a generated first mark

[Station.intrinsic](../../../Rule30/CompassBellCrestStationProof.lean) proves a
fixed local alarm equivalence for **two inputs of one program**. The
source table is `(1, ε, 10)` with phase 1 marked. Start in phase 0.
Watch `01` at sites 0 and 1 from tick zero, including every intermediate
tick. There is no run-time choice of a probe site or of a test time.

| Tape | CTS states as pairs of phase and tape | First 01 | Certified silent from |
|---|---|---:|---:|
| `1` | (0, 1) → (1, 1) → (2, ε) → (2, ε) | 3,740 | |
| `10` | (0, 10) → (1, 01) → (2, 1) → (0, 10) → … | never | 3,880 |

The first rule consumes the input one and **writes a fresh one**. On
the positive input this new one is the complete marked tape. Neither
input is already marked. The negative input runs forever, including
visits to the marked phase carrying a zero head.

## Physical rows

[StationMount](../../../Rule30/CompassBellCrestStationMount.lean) gives one
encoding. The period to the left is the 155-cell
[control wall](../../../Rule30/WatchEncoding.lean) starting at site 0 and
running outwards. The 143-cell right period starts at site 59. Read
these integers with the low bit at the first site.

| Region | Tape 1 | Tape 10 |
|---|---|---|
| Sites 1 through 58 | `0x15689da6abf1de4` | `0x15609da6abf1de4` |
| Site 59 onwards | `0x54cf259fb5dc7f382511a0731f6eac276848` | same |

Only **site 48** differs. From there to the right these two rows are
pilot snapshots of ages 21 and 281. The proof covers every site of
the infinite exterior at all later ticks.

## What is read, and when

[StationClock](../../../Rule30/CompassBellCrestStationClock.lean) gives a shorter
Bell clock for general marked tables. Its quotient is 1 on the empty
word. On a nonempty word multiply the suffix quotient by 16 and
subtract a fee between 1 and 13. The fee makes the residue modulo 13
equal to 0 for a marked one, 10 for any other one, and 9 for a zero.
At age `2 × 16^j × quotient + 1`, pilot rays 2 and 10 show the marked
bit and the head bit. This identity alone requires knowing the opening.

For the two installed rows,
[StationState](../../../Rule30/CompassBellCrestStationState.lean) gives one
input-independent state comparison. Read the cells at sites
`48+t, 54+t, 58+t, 61+t, 62+t`. The comparison times begin
`0, 396, 472, 568, 648`. Starting with 472, repeat the last three
times with 312 added each cycle. All gaps are between 76 and 396.
[StationScope](../../../Rule30/CompassBellCrestStationScope.lean) defines the
fixed decoder. It recovers the complete phase and tape at every source
step, including all later empty states. Tick 396 is the marked
singleton's short Bell age 417 minus 21. The other sampling times
exploit periodicity for these two trajectories.

The cadence is external to this state comparison. The alarm ignores
it. There are 15 earlier raw flag pulses on even ticks alone, starting
at 6 and spaced by 26. The complete moving right half-line on the
positive input at tick 396 also occurs on the negative input at 136.
A test of that snapshot alone would accept both.
[Station.report](../../../Rule30/CompassBellCrestStation.lean) proves that
the first stationary alarm occurs exactly 3,344 ticks after the unique
marked opening, if one exists.

## Proof and interventions

[StationPrefix](../../../Rule30/CompassBellCrestStationPrefix.lean) transfers
finite certificates to arbitrary right exteriors. It uses the full
left half-line and the first 4,062 sites on the right. On the silent
branch the checked gap reaches a stable 13-bit prefix at tick 3,880.
For any proposed later alarm one may truncate the right exterior far
enough to preserve its entire cone and apply the existing stability
theorem. This rules out every later alarm.

The following are **separate diagnostic runs**. Each flips one cell
after observing tick 396, leaving all other cells unchanged. Times
in the table count from the original installation.

| Input | Site | Change | First 01 | Certified silent from |
|---|---:|---|---:|---:|
| `1` | 444 | 0 → 1 | never | 2,830 |
| `1` | 450 | 1 → 0 | never | 2,380 |
| `1` | 458 | 1 → 0 | never | 2,740 |
| `10` | 444 | 1 → 0 | 3,110 | |

[StationDiagnostic](../../../Rule30/CompassBellCrestStationDiagnostic.lean)
checks these comparisons. On either trajectory, fixing just site 444
to zero gives an eventual alarm and fixing it to one prevents one.
On input `1` either of the two high cells separately controls the
outcome with the other cells held fixed. Nothing here establishes a
three-input truth table for simultaneous changes.

The simulation uses bounded tapes, a fixed positive mark time and a
three-state silent loop. Extending this installation to arbitrarily
late first marks and arbitrary programs remains open.

## Replay

```sh
lake build Rule30.CompassBellCrestStation
python -m research compass_bell_crest_station --diagnostic
python -m unittest discover -s tests -p test_compass_bell_crest_station.py
```

The replay evolves the full light cone through tick 4,000. It checks
sites 0 and 1 on every row and separately compares all 154 retained
pilot cells with a second cone. The unchanged runs each cover 37
source states. Use `--backend python` for the integer implementation
or build `orbit_fast` for the native implementation.
