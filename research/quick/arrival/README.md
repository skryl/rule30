# A one-cell selection among thirty first reports

Import `Rule30.QuickMixerDelay` and use the namespace
`Rule30.Quick.Seven.Mixer.Delay`. All thirty rows use the same
[absorbing alarm](../mixer/README.md) clock and detector. The left
half-line is identical, the first sixteen positive sites are identical
and the right half-line is zero beyond site 922.

The default row `initial base` is quiet until tick **3233**. The
five-cell word 00001 then occurs at sites 1 through 5 every 108 ticks,
with no extra reports. Flipping one positive site in that same initial
row selects any earlier slot `j` from 0 through 28. Its first pulse
is exactly at `101+108*j` and continues every 108 ticks forever.

| Slots in order | Physical sites to flip |
|---|---|
| 0–4 | 19, 40, 72, 95, 122 |
| 5–9 | 157, 170, 200, 226, 248 |
| 10–14 | 278, 301, 332, 311, 375 |
| 15–19 | 421, 389, 418, 442, 507 |
| 20–24 | 539, 566, 591, 611, 642 |
| 25–28 | 667, 697, 811, 911 |

The only one-to-zero flip is site 311. All other changes set a bit.
For example, setting site 911 advances the first pulse to tick 3125.
After initialization the controller runs autonomously.

* `unchanged` proves the complete default trace.
* `trigger` proves the one-cell change, complete prior silence and
  all subsequent pulses. `changed` gives the equivalent set of times.
* `fixed_tails` gives common periodic tails for all thirty rows.
* `Mixer.arrival` works for any index and any suitable right input
  with a finite certificate for that index. The exhibited inputs cover
  thirty slots. Existence for every index remains open.

Run `python3 -m research quick_arrival` alongside `quick_mixer.py` and its
dependencies. The script replays the physical cones through tick 4097.
The Lean proof establishes the full infinite traces from the certificate
and the absorbing feedback law.
