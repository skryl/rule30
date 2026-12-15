# A passing delivery at the stationary clock

Start [Chime](WATCH_HEAD_CANAL_CHIME.md) at cell `41n`, with `n>0`.
The oscillator is fixed at cells −3 through 0. Its initial phase is
`n mod 13`. Taking `n=13k` keeps the same oscillator phase over
arbitrarily large distances. The detector checks the next 13-tick return
of site 0 on every tick, or equivalently the first appearance of
`0010` there on the four-site face.

The moving Queue's actual write at tick 170 puts `0110` on its four
tape rays. Compare all sixteen assignments there, with time zero fixed.
The assignment `0110` means no edit. Keep the rest of the universe
unchanged, including the receiver.

For this table the five port cells are listed in increasing order,
sites 4 through 8. Let `T = 1148 + 129n`.

| Observation | Unedited `0110` | Every other assignment |
|---|---|---|
| Every phase-four sample before T | 11110 | 11110 |
| T | 11011, passes | 11110, passes |
| T + 13 | 00010, requests break | 11110, passes |
| T + 21 | First missing high and first 0010 | Regular 13-tick rhythm |
| All later phase-four samples on rejected histories | | 11110 forever |

At T one bit suffices to control the entire outcome. Setting site 6
high gives an uninterrupted oscillator on all sixteen histories.
Setting it low gives the first break at exactly T + 21 on all sixteen.
The ordinary Rule 30 run already puts that bit low exactly on the
successful assignment. These interventions test causality. They supply
no runtime input to the ordinary run.

The intermediate stations carry the same preliminary delivery.
For any regenerative Canal packet with an arbitrary higher continuation,
the next station 41 sites west reads idle after 96 ticks, passes `11011`
after 109, reads `00010` after 122 and emits a new packet after 129.
At tick 109 setting just site 6 high, just site 7 low, or restoring
the whole idle field silences this and every remaining station.
With the sixteen-cell context fixed except for those five ports, the
32 possible settings split into 19 immediate requests, 4 passing
deliveries producing a request one cycle later, and 9 permanent locks.
For a passing delivery the four successful choices are exactly those
with sites 4 and 5 high and sites 6 and 7 different.

## Scope and replay

The same single-bit test works locally at `n=0`. Some artificial low
settings there cause an earlier local break after 8 ticks instead of 21.
There is no claim that each such artificial trip regenerates a packet.
The result also extends across the [prepared command prelude](WATCH_HEAD_CANAL_CHIME_LEAD.md).
That installer computes a launch window and uses an inverse strip.
Direct Chime has no such preparation. The port cannot recognize a
four-bit word in arbitrary contexts. No theorem here encodes all cyclic
tag programs.

Run from the repository root.

```sh
python watch_head_canal_prime_wire.py 13
python -m unittest test_watch_head_canal_prime_wire
lake build Rule30.WatchHeadCanalPrimeWireLead
```

The Python replay evolves the full ordinary light cone and checks
permanent negative closure at the sender or receiver. A sender lock
may precede T. Every tick through T is still checked at the receiver.
The Lean results are in `Canal.Prime`. The main statements are
`traffic`, `precedes` in `Wire`, `response`, `restore`, `Wire.result`,
`Wire.disrupted`, `Wire.normalSafe`, and `Wire.prelude`.
