# An emitted bit distinguishes halting from looping at two fixed sites

Run the two-rule cyclic tag program `(0,10)` on `01` or `11`. At the **first
high at site 44**, ring exactly if site 0 is high on that same tick. One
seen-high flag suffices. The observer receives no phase, word, distance,
emission time or clock. It can start at any time up to and including that
first high, even after the emitted bit has begun its journey.

| Input | Tape after two deletions | Source outcome | Site 0 at trigger | After one earlier edit |
|---|---|---|---|---|
| `01` | `10` | halts after five steps | 1 | 0 |
| `11` | `010` | loops through `10`, `010` | 0 | 1 |

Both original symbols have left the queue before the observed command.
The first deletion emits nothing or `0`. The second emits `10` in both
cases. Consequently the third head is the first generated `1` on the
halting run and a generated `0` on the looping run. The physical Queue
head at emission uses the complemented voltage. During propagation it
becomes the literal head value at the sampled station.

## Placement and intervention

Use `PulseLatch.install u b`, a translated finite prepared Queue row on zero
background, with the first symbol `b` and the second symbol high. Its
address is `001001` followed by any extra bits `u`. Put
`L = 2^32 Σᵢ uᵢ 8ⁱ`. The extra bits choose a displacement and are separate
from the source tape. Both rows start at the same western pulse
`−537952269 − L`. From that edge through offset 14, and everywhere farther
west, they agree for all time in the westbound frame.

| Input | Emission tick | Edited site | First high at 0 | First high at 44 |
|---|---:|---:|---:|---:|
| `01` | 41,074,688 | −495,140,908 − L | 536,215,552 + L | 536,215,596 + L |
| `11` | 324,157,440 | −211,992,620 − L | 536,150,016 + L | 536,150,060 + L |

The comparison run toggles exactly the physical head cell on its emission
tick, then evolves by Rule 30. Both sites are still silent at intervention.
Every earlier sample at site 0 agrees and site 44 agrees through its
trigger. The verdict reverses on that trigger in both comparisons.
The untouched run uses no intervention. The proof concerns these two
inputs and arbitrary added distance. It does not give a finite-state halt
detector for general source tapes, nor a recurrent alarm.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Solo.PulseLatch`.

* `DoubleRelayBobbinTrackSoloPulseHeader` certifies the literal 12-bit
  master, period 16,384, tap 7 at −33, and the two reachable voltages.
* `DoubleRelayBobbinTrackSoloPulseSource` proves `loop`, `halts`, `head`,
  `timings`, `align`, `together`, and `unbounded`.
* `DoubleRelayBobbinTrackSoloPulseRaw` reads the unmodified orbit in
  `at_site`.
* `DoubleRelayBobbinTrackSoloPulse` gives `generated`, `east_agrees` and
  `pair` for the normal and one-edit schedules.

Run `python3 -m research double_relay_bobbin_track_solo_pulse` and
`python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_pulse.py'`.
The replay uses the eastern 45 rays sufficient for both fixed columns
through the decision. Packed toward the east, their update is
`x ^ ((x >> 1) | (x >> 2))`. It checks all 2²¹ updates needed to toggle
only the lowest bit. A toggle commutes with this update, so two such
intervals restore the entire band. This allows exact skipping of long
silent intervals on either branch. The final 45 samples of each column
are obtained by direct evolution. The common western prefix is evolved
separately from the same master using its westbound recurrence.
