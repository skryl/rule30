# Tow — two generated contacts launch a westward packet

The [Harbor](../harbor/README.md) successor can send its result
arbitrarily far to the west. The detector always watches sites −53…0
for [Steer's arrival word](../../quick_library/steer/README.md). It uses no time,
position, phase parameter or queue reader.

## The port

At any one tick put the low 33 bits of `0xc6a13b46` at j−33…j−1,
least significant first. Below that use the period-137 steering plate
aligned at j+54. At j…j+11 require the word `0xcf8 + 4A + B`. Every
site from j+12 east is free. For every such row Lean proves these outcomes.

| A at j+2 | B at j | Ticks until marker | Marker site | Direction |
| --- | --- | --- | --- | --- |
| 0 | 0 | 155 | j−44 | west |
| 0 | 1 | 2 | j−33 | east |
| 1 | 0 | 24 | j−31 | east |
| 1 | 1 | 2 | j−33 | east |

For j = 44 + 19m and m ≥ 8, two lows give the first report exactly
155 + 65m ticks later. Every other assignment gives permanent silence.
The port checks include arbitrary replacements of the two cells alone.

## One actual successor

For every n ≥ 0 choose j = 35175 + 2603n. At initialization install
the unchanged Harbor suffix from j−768 to the east. On the west use
Steer's finite inverse to prepare the same port at tick 768. The
preparation depends on the suffix. It uses its boundary columns through
tick 767 and never prescribes either output contact. Beyond the finite
patch both exteriors are fixed independently of input and distance.

For every X/Y word plus one zero the raw five-rule clock takes its
first step in three strobes. The two contacts are exactly its moving
ranks 4 and 5. The fixed detector first fires at 121108 + 8905n iff
that first pop empties the tape. Otherwise it stays silent for all
time. The eventual verdict agrees with full exhaustion on Yⁿ0. As in
Harbor, only three suffixes occur. X0 empties later and is missed.

The general preparation works for **any one prescribed tick** and
any upper ray yielding the specified 12 bits there. It needs the tick
in advance. We still need a port that stays armed or returns on its own
until an unknown exhaustion time.

Import `Rule30.WatchHeadCanalTowResult`. See `Ready.launch`, `route`,
`diagnostic`, `positions`, `physical` and `first` in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow`.

```sh
make orbit_fast
python -m research watch_head_canal_tow --diagnostic
python -m unittest discover -s tests -p test_watch_head_canal_tow.py
```
