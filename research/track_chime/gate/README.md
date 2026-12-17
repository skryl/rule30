# A stationary gate with five independent input labels

The [four-high reader](../overview/README.md) has five states, including a latched
state. To run it physically, a register must listen to a pulse in a selected
state while keeping the other possibilities distinct. This gate does that
in 13,054 ordinary Rule 30 ticks.

At the beginning and end the register starts at x = 0. The same western
control works for all branches. At t = 12,572 label 5 presents the pair
`01` at x = 160,161. Let a,b,c be the actual cells x = 162,163,164 at
that tick. The sampled value is `a && (b || c)`.

| Starting label | Arrival delay | Ending label |
| --- | ---: | --- |
| 5 | 0 | 10 for low, 4 for high |
| 6 | 2 | 5 |
| 9 | 3 | 11 |
| 4 | 10 | 13 |
| 12 | 11 | 12 |

Every output label is distinct. An arbitrary subsequent 16-label table
can therefore update exactly one state depending on the live sample and
map the others independently. The delayed arrivals bypass the sample.
The theorem covers every eastern continuation after the initial packet.

## Physical check

Run `python -m research track_chime_gate` or
`python -m unittest tests/python/track_chime/test_track_chime_gate.py`. With zero exterior,
phase 5 alone produces `01010` and returns 10. Setting just x = 31 in the
initial row produces `01110` and returns 4. Both use the identical western
control. Neither trajectory receives any post-start edits.

[TrackChimeGateCode.lean](../../../Rule30/TrackChimeGateCode.lean) checks the eight
direct and four delayed paths. [TrackChimeGate.lean](../../../Rule30/TrackChimeGate.lean)
proves `Gate.returned` for actual Rule 30 rows, including restoration of any
chosen western continuation. The gate does not establish a channel from
the unbounded queue to the three sampled cells. Connecting that source
without an external schedule remains open.
