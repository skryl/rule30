# A generated zero test controls a three-cell alarm and every higher slot

Put either of these seven bits at sites −3 through 3 and leave
everything else blank. The two inputs differ only at site 0. At
every tick `t`, test for `000` at sites `t−2, t−1, t`. This fixed
test moves east one cell per tick. It has no state or schedule.

| Seed | Counter | Site −1 at tick 1 | First reports | All later reports |
| --- | --- | --- | --- | --- |
| `1101111` | 1 | 0 | 5, 6 | Every eight ticks from each |
| `1100111` | 0 | 1 | None | None |

Rule 30 generates the bit in the third column. It controls both
the reporting mode and the data moving through the
[register](../stream/README.md). A separate sensitivity check
reverses only that generated zero on the first run. Site −1 changes
two ticks later, every future report disappears, and **each higher
slot changes repeatedly**. Neither ordinary run receives any writes.

The detector follows the right edge. It tests a two-bit counter
and one control bit. A program that uses the higher memory to choose
its next instruction, a second independently controlled counter and
a universal halting alarm are open.

## Replay

```sh
python3 -m research penta_toll_swift_reach
python3 -m research penta_toll_swift_reach --last 128 --lower 1000 --spacing 13 --cycles 18
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_reach.py' -v
```

The first table covers all eight inputs. `--suffix` supplies arbitrary
extra cells starting at site −3 and extending west. The two lists of
differences use the two fixed seeds above. Each entry is the first
observed index `m` at or after `--lower`, using odd spacing
`D = --spacing`. The original cell is zero and the comparison cell
is one at the indicated observation. For the ordinary pair the site
is `D m`. For the isolated change it is `D m − 1`. Slot `k` reaches
site `j` at tick `j+k`. The last line gives periods on the single
marker orbit. Its direct computation takes longer at greater depths.
The tests check the packed bits and the alarm against independently
evolved Rule 30 light cones.

## What the first update computes

The low counter bit `a` is at site 0, the high bit `b` at site −1 and
control `c` at site −2. The counter is `q = a + 2b`. Three ones at
sites 1 through 3 set the clock phase. The remaining western cells
are arbitrary. The first update puts

```text
L = c XOR (q ≠ 0)
```

at site −1. At the same time the two counter cells become `3−q`.
On each later pair of ticks they decrement modulo four. The generated
bit `L` is held on odd ticks. On intervening ticks its cell takes
the XOR of `L` and the current counter's nonzero bit. For every
tick, including tick zero, the alarm fires exactly when

```text
L = 0   and   (2q + 1 + t) mod 8 < 2.
```

Changing just `L` after the first update reverses every later
opportunity to report. The same stationary site also changes at
tick three exactly when `q < 3`. See [the initial gate](../../../Rule30/PentaTollSwiftWakeProbe.lean),
[the recurring countdown](../../../Rule30/PentaTollSwiftWakeProbeHold.lean),
[the two seeds](../../../Rule30/PentaTollSwiftWakeProbeWitness.lean)
and [their unbounded effects](../../../Rule30/PentaTollSwiftWakeProbeDeep.lean).

## Why a single change reaches all depths

For the first seed, the ordinary run is also a translate of the
single-marker row after three ticks. A moving ray has fixed
`site − tick`. With a blank eastern tail, any finite set of rays
returns after a power-of-two delay. A one-cell difference stays on
its ray forever because Rule 30 is permutive in its left argument.

At a return of the original prefix, all slots through the target
are low. The source ray is high in the comparison. If the target
remained low long enough in that comparison, the Rule 30 update
would force every cell between it and the source to have been
zero. In particular the changed source would be zero, a contradiction.
Every odd grid visits the required phase. This gives a difference
in each block of `2^(k+3)` tested stations for target slot `k`.
Different target slots can have different witness dates.

The [forcing lemma](../../../Rule30/PentaTollSwiftWakeReach.lean)
and [all-depth comparison](../../../Rule30/PentaTollSwiftWakeReachAll.lean)
apply to any generated source on the marker-only orbit. For a
finite literal input they hold whenever the source slot `s` exceeds
the input length, so its initial cell and all cells west of it were
blank, as was the cell immediately east. The isolated source is
chosen once for every target.

## How a raw gap encodes the entire prefix

On the single-marker row the longest zero run of slot `k` has length
`floor((k+4)/2)`. It starts exactly at a reset of the prefix through
that slot, including the phase cell. Hence the slot itself retains
the whole prefix period. Across increasing slots the first twelve
least periods are `4, 8, 8, 16, 32, 32, 64, 64, 64, 64, 64, 64`.
They never decrease. On the first two modes of the unshifted
register a change at slot 2 exchanges the two alarm sequences.
When it stops the alarm it also removes all later maximal gaps
on every ray of depth at least two. The three-cell alarm itself
never counts a gap.

See [the reset criterion](../../../Rule30/PentaTollSwiftWakeReachReset.lean),
[exact periods](../../../Rule30/PentaTollSwiftWakeReachCycle.lean),
[the moving alarm](../../../Rule30/PentaTollSwiftWakeReachAlarm.lean)
and [its sensitivity and payload capacity](../../../Rule30/PentaTollSwiftWakeReachSwitch.lean).
