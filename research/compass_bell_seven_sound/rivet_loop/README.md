# A recurring high input and a one-cell request

A single fixed Rule 30 row produces a high-high comparison every
26 ticks, forever. For **any** j, change **just site −26j−25**
in this initial row. The first j high-high comparisons still
succeed. The next one loses a high. **010 at absolute sites
0 through 2** occurs for the first time at tick 26j+25.

No fresh comparison blocks are required. The permanent row has
a 4,058-cell patch, a period-2,444 left exterior and a blank right
exterior. The single changed site can be arbitrarily far inside
that left exterior. The initial rows can agree on any specified
finite interval around the receiver. The [one-cell theorem](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopHigh.lean)
gives these same two orbits for growing cyclic tag computations.

## Six sites show the clock

Read the cells at −2, −1, 1, 2 and 3. A marker occurs if either

* sites 1 through 3 read 101, or
* sites −2 and −1 read 00 and sites 1 through 3 read 010.

These markers occur **only** at ticks 12, 25, 38, 51 and so on,
through the first lost high or forever. Site 0 carries the output
and plays no part in selecting a marker. Call a marker accompanied
by a high the clock pulse. A marker accompanied by a low is the
first missing pulse. The three-cell 010 alarm detects the same
first loss without examining the western cells.

On the fixed preparation the three sites −1, 0 and 1 show 001
at every tick 26i+24. These are the complemented western input,
the center and the generated eastern high. The local rule gives
a one at the center on the next tick. On the requested comparison
the same three sites instead show 101. The high from site 1 now
cancels the incoming high from the west, producing a zero.

The [arrival proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopFront.lean)
uses the rightmost changed site. Any information farther west is
allowed. Thus requests can be superposed independently by flipping
any number of the specified sites. The first wins. The receiver
allows all forty [Rivet](../rivet/README.md) entrance
words, and its initial row can be arbitrary above site 11.
The [pulse proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopClock.lean)
covers the last approach, where the western marker bits can already
change.

There are two separate diagnostics on the requesting orbit. Put
T = 26j+25. At **any** tick u before T, flipping the single cell
at u−T restores a high on the marker at T and prevents every
alarm through T. Or change only site 1 at T−1. This second edit
tests the actual eastern high. The center at T becomes high and
the 010 alarm disappears at T. The [diagnostics](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopEdit.lean)
give no guarantee about later ticks. The original run has no
intervention.

## A generated tag mark after arbitrarily many contacts

Use the six-phase [Rise table](../../compass_bell/crest_rise/README.md) on walks
with m = 2ᵏ−1 up steps and n < 2ᵏ down steps, in any order.
Write n in k bits. For **each** zero bit j independently, flip the
initial site −26j−25. This requires no first-mark test. If all
bits are one, the installed orbit is the same permanent row for
every k.

| Walk | Low digits of n first | Flipped sites | First marked command | First loss |
| --- | --- | --- | ---: | ---: |
| 11111110000000 | 111 | None | Never | Never |
| 1111111000 | 110 | −77 | 293 | 77 |
| 111111100 | 010 | −25, −77 | 29 | 25 |

For the first two walks, the period-13 pulse first differs at
tick 77. Their physical initial rows differ at **one cell**.
The first two source passes of the second walk process 36 and
78 symbols. The third has 183 symbols and marks on its delimiter.

On every live pass j the center at 26j+25 is low exactly when
the actual generated pass marks. Through the initial k digits
the operand pins give the true pair of digits at each comparison.
Beyond those digits an equal input continues with 11 comparisons
forever. Their verdict still agrees with every later unmarked
pass. The physical pins then carry permanent high inputs, while
the population digits have ended.

The [source result](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopRise.lean)
is nonregular as a predicate of these original source tapes.
It is also equivalent to empty-tape halting of the corresponding
[Drain](../../general/drain/README.md) compilation. The physical input is a sparse
request mask prepared from the initial counts. It discards the
walk order and can even discard its length. The set of masks
that trigger a loss is regular. The receiver needs no external
scheduler, but the installer supplies the requests. The generated
source tape does not drive an unrestricted sender here. This leaves
general tag halting and universality open.

## Reproduce

The [replay](compass_bell_aperture_seven_sound_rivet_loop.py)
constructs the fixed background once. It makes only the requested
initial changes, runs the raw orbit and checks Rise separately.

```sh
python -m research compass_bell_aperture_seven_sound_rivet_loop 1111111000
python -m research compass_bell_aperture_seven_sound_rivet_loop 1111111000 --flip 66 -11 --through 77
python -m research compass_bell_aperture_seven_sound_rivet_loop 11111110000000
python -m research compass_bell_aperture_seven_sound_rivet_loop --mask 0000000001
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_rivet_loop.py
lake build Rule30.CompassBellApertureSevenSoundPortRivetLoopSignal
```

In namespace `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Loop`,
see [the repeating preparation](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoop.lean),
[the finite encoding](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopCode.lean)
and [the complete clock statements](../../../Rule30/CompassBellApertureSevenSoundPortRivetLoopSignal.lean).
