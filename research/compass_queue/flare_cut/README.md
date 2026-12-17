# A stationary four-cell alarm with a permanent one-cell veto

[Cut.Double.range](../../../Rule30/CompassQueueFlareCutSlot.lean) gives a single
Rule 30 experiment for a family of cyclic tag computations. All trials
use **site 10**. Watch for **1100 at sites 7 through 10 on every tick**
from time zero. The first report is on the marked command row itself.
A second detector, **0011 at sites −2 through 1**, gives its first
report exactly 16 ticks later.

At each phase-one trial up through the first mark, the four sites
read `110` followed by the complement of the current source head.
Site 10 is low one tick earlier in both cases. Compare the ordinary
orbit with a separate copy in which just site 10 is inverted on the
trial row, before reading that row.

| Source head | Ordinary trial | Copy with site 10 inverted |
|---|---|---|
| 0 | Neither alarm fires through this trial's 16-tick deadline | Immediate 1100, first 0011 after 16 ticks |
| 1 | Immediate 1100, first 0011 after 16 ticks | Both alarms silenced forever |

These claims include all earlier ordinary ticks. Each diagnostic starts
again from the unmodified orbit. No reset, edit, scheduled sample or
external clock is used to obtain either ordinary alarm.

## Source and encoding

Use the [Bell Crest Relay](../../compass_bell/crest_relay/README.md) program
`(1, 1, 01)`, starting at phase 0 with phase 1 marked. The input is
n independent blocks `b01`, then one more bit c, for n ≥ 1. Call the
independent bits b₀ through bₙ, with bₙ = c. The first marked command,
if any, is `3(n+i)+1`. Choose i = 0 if b₀ is one. Otherwise use the
first zero among b₁ through bₙ. If there is none, the nonempty source
continues producing symbols forever. This description follows from
the source calculation. The installer never searches for i.

[Cut.Double.install](../../../Rule30/CompassQueueFlareCutFixed.lean) uses the
Relay board with twice the spacing. The patch starts at site 9 and
has length `1435+3212n`. The left period is 143 and the right tail
is zero. At sites j below `123+572n` take Flare background bit
`47+(j−9)` and make exactly these assignments.

| Physical site | Bit |
|---|---|
| `21+286n` | b₀ |
| `22+286(n+i)` for 1 ≤ i ≤ n | bᵢ |

At `123+572n` install the eight bits of 176, low bit first, then
zeros except one at `1443+3212n`. The isolated one helps prove
uniqueness of the full source configuration. Both detectors read
only their four fixed cells. The installed layout is equivalent to
inserting an ordinary `101` between successive blocks and before c.
[Cut.Double.paired](../../../Rule30/CompassQueueFlareCutDouble.lean) proves
that this doubles the trial index of the first mark. The simulation
and source comparison below refer to the **original** tape.

For each n, one productive unmarked tape and all n+1 possible first
report dates have the same length. Each date is realized by changing
one installed cell from that silent reference. The exact physical
row equality is [singleCell](../../../Rule30/CompassQueueFlareCutSlot.lean).

## Command rows

[Cut.Double.direct](../../../Rule30/CompassQueueFlareCutDirect.lean) relates
source command j to tick

```
572 floor(j/3) + 24 (j mod 3).
```

Thus trial k, command `3k+1`, occurs at tick `24+572k`. The relation
is single-valued. Its proof can use the entire infinite row. The
command cadence is used to compare runs and define interventions.
The detector watches all ticks. [writtenBit](../../../Rule30/CompassQueueFlareCutResult.lean)
identifies the complement of site 10 with the symbol at index
`3k+1−length(input)` in the concatenation of actual source writes
once the original input has been consumed. Every first mark in
this family is generated.

This construction exploits a specific program and input language.
The row simulates the decision on this family by a periodic array of
input bits. It gives no general readout of moving Queue taps and no
bounded local decoder of the full source. Empty input stays silent.
Outside the language, `0101` aliases `0011` and their source answers
differ.

## Why a one-cell change lasts

* [CutSignal](../../../Rule30/CompassQueueFlareCutSignal.lean) checks the
  initial cone for a single discrepancy. After 22 ticks its ten-bit
  word is 320, with the low site in the least significant bit.
* [Cut](../../../Rule30/CompassQueueFlareCut.lean) proves that each 13-site
  passage over 26 ticks alternates the word between 320 and 800.
  Both higher extensions are checked at each step. Double spacing
  ensures an even number of passages, so the contact at site 9 has
  profile 320.
* [CutPin](../../../Rule30/CompassQueueFlareCutPin.lean) checks that the
  signal reaches site 10 after two more ticks. On a miss, a flip
  there launches an ordinary return pulse.
* [CutLock](../../../Rule30/CompassQueueFlareCutLock.lean) checks all 32
  relevant extensions on a success. Seven ticks after the edit
  the altered orbit is in the stationary nine-bit shield starting
  at site 6. Its eleven-phase invariant lasts indefinitely with
  arbitrary higher cells.
* [CutPanel](../../../Rule30/CompassQueueFlareCutPanel.lean) excludes 1100
  on all seven intervening ticks and in every shield state. On
  unedited rows it also excludes 1100 throughout every earlier
  wait. This justifies scanning continuously.

The [original Relay cadence](../../../Rule30/CompassQueueFlareCutTrial.lean)
also admits permanent vetoes. For even trials flip site 10 two ticks
after the Relay comparison. For odd trials flip site 8 four ticks
after the comparison. That version retains the original 0011 alarm.

## Replay

```sh
lake build Rule30.CompassQueueFlareCutSlot
python -m research compass_queue_flare_cut --blocks 0111 --last 0 --diagnostic
python -m research compass_queue_flare_cut --blocks 0111 --last 1 --diagnostic
python -m research compass_queue_flare_cut --all 5 --diagnostic
python -m unittest discover -s tests -p test_compass_queue_flare_cut.py
```

| Input | Marked command | First 1100 | First 0011 | After flipping site 10 at tick 4600 |
|---|---:|---:|---:|---|
| `0011011011010` | 25 | 4600 | 4616 | Neither alarm ever fires |
| `0011011011011` | none | never | never | 1100 at 4600 and 0011 at 4616 |

The replay samples the free orbit before comparing to a direct
cyclic tag run. Diagnostics repeat the experiment separately for
every tested trial. After a successful veto the script explores
all extensions of the observed nine-bit shield word, assuming the
proved western background. Lean proves the infinite claims.
