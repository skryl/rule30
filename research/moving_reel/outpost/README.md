# A distant Rule 110 result arms a stationary alarm

A single Rule 30 orbit computes a Rule 110 answer, carries it any
prescribed distance west and feeds it into a second Rule 110 gate.
The receiver can report the outcome once or repeat the report forever.
The same detector works at **every tick**, for all distances and all
eight source triples. Only one sample per active turn distinguishes
the entire sensor column from the silent case.

## From three source cells to the receiver

Choose a hop count `m ≥ 0`, an enable bit `a` and source inputs
`A B C`. Set `j = 10 + 2m`, `τ = 19 + 4m` and
`v = R110(A,B,C)`. The sites east of `j+2` are free. The western
controller is common to all source triples.

| Tick | Site | Result |
|---:|---:|---|
| 0 | j | Three literal cells `C, !B, !A` |
| 4 | j | Computed answer `v` |
| 11 + 4k | 5 + 2(m−k) | Three cells `v, 1, 1` at every handoff 0 ≤ k ≤ m |
| τ | 0 | Three cells `v, 0, !a` encoding `a, 1, v` |
| τ + 14 | −6 | Second answer `R110(a,1,v) = !(a && v)` |

[Wire](../../../Rule30/MovingReelWire.lean) proves the local commands.
Their low-bit-first words, widths and durations are `221/8/5`,
`86/8/6`, then `29/6/4` repeated m times and finally
`40/13/8` if disabled or `220/13/8` if enabled.
[Transit](../../../Rule30/MovingReelTransit.lean) proves the packet and the
remaining western load together by induction. At tick 11 the 6m cells
immediately west of the packet are a single periodic field `1110`
ending with zero. This [carrier](../../../Rule30/MovingReelCarrier.lean) shifts
two cells west every four ticks.

## Exact reports

Each report is the same [stationary alarm](../station/README.md).
Either read 4,580 cells starting at −5,043 simultaneously or read
4,096 consecutive samples at −948. The dates below are the starts of
the words. A detector can simply check every possible start.

* **Once.** [Receiver](../../../Rule30/MovingReelReceiver.lean) and
  [Outpost](../../../Rule30/MovingReelOutpost.lean) prove both tests succeed
  exactly at `1122 + 4m` if `a && v`, and never otherwise. This
  installation uses a finite patch between a fixed alternating west
  and a blank east. With the enable set, changing only site `j+2`
  switches `011` to `111` and removes the only report.
* **Every turn.** [Chime](../../../Rule30/MovingReelChime.lean) and
  [Bell](../../../Rule30/MovingReelBell.lean) prove both tests succeed exactly
  at `1122 + 4m + 13270k` for every `k ≥ 0` if `a && (v == b)`,
  and never otherwise. The polarity `b` selects the answer to report.
  At `τ + 13270(k+1)` sites 0 through 2 return as `000` when active
  and `111` when silent. Low polarity uses a single repeated table.
  High polarity changes only the first table. The western profile is
  eventually periodic and its period may depend on the installation.

During a long approach, a candidate starting at t with `t+1000 ≤ τ`
has equal readings at offsets 11 and 19 by the carrier's eight-tick
period. The alarm requires opposite readings. The station's blank
interval and its launch pattern then exclude spurious starts near
arrival. For the single report the sensor stays high from `τ+13270`
onward, while the word ends low.

[Defect](../../../Rule30/MovingReelDefect.lean) gives a sharper comparison.
For two sources on the same receiver the sensor columns agree at
every tick unless their decisions differ. Then they differ **only**
486 ticks after each possible report start, low when active and high
when silent. In particular there is no earlier leakage at this site.

## Diagnostic and verification

[Probe](../../../Rule30/MovingReelProbe.lean) and
[Veto](../../../Rule30/MovingReelVeto.lean) isolate the carried bit. In a
separate diagnostic, invert only the first cell of any handoff
`k = 0,…,m` and resume Rule 30. The **entire** sensor column then
equals an ordinary run with the opposite answer. This includes every
later report in repeating mode. The normal construction has no edits.

```sh
lake build Rule30.MovingReelDefect
make orbit_fast preload_fast
python3 -m research moving_reel_outpost --hops 1000
python3 -m research moving_reel_outpost --hops 5000 --repeat 3
python3 -m research moving_reel_outpost --hops 5000 --repeat 3 --flip 1819
python3 -m unittest discover -s tests -p 'test_moving_reel_outpost.py'
```

The [native replay](moving_reel_outpost.py) checks every handoff,
every sampled sensor tick and the spatial words at expected launch
times. For repeating mode it builds the requested turns plus one
for the western light cone. At 5,000 hops the enabled `011` source
reports at ticks 21,122, 34,392 and 47,662 in three observed turns.
The `111` source stays quiet. The diagnostic swaps these outcomes.
Lean proves the claims beyond any finite replay.

This is a one-bit link over arbitrarily large distances. Its trip
length and control settings are chosen at initialization. The
repeating receiver retains one decision. Autonomous access to a
growing collection of independently writable bits is still open.
