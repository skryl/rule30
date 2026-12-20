# A decrement with a physical underflow bit

One Rule 30 row starts with an integer `2h` and subtracts one per stage through the
first attempt to subtract from zero. The positive and underflow cases produce
different raw cells, including the two cases where the new count is zero.

| Input i | Residual pulse groups | Marker | Raw cell | Following tape |
| --- | --- | --- | --- | --- |
| i ≥ 2 | i−1 | M1 | 1 | s |
| 1 | 0 | M1 | 1 | s |
| 0 | 0 | M0 | 0 | change(s) |

The cell at tick `220 + 456j`, site `−92 − 176j` is high for `j < 2h` and
low at `j = 2h`. The initial row has a finite input patch, period 632 to
the west and period 20 to the east. The two exterior words and phases are
common to all inputs. Increasing h requires no change to the repeated
decrement circuit. The gate moves west.

## How a delayed copy provides the decision

A cut at ray r reads sites `t−r+1` and `t−r+2` in increasing order.
The trits for 00, 01 and 1x are 0, 1 and 2. One pulse Q is
`200212201220`. One logical unit is four pulses. At the start of a
stage, the trit stream begins with `Q^(4i) F` where
`F = 20020201222121222012201220`.

The field word `1000111000111101` occupies 278 rays and turns this stream
into `Q^(14+4i) R`. The full guaranteed prefix R is

```
2002122000202012221200212221212020122212120020202002020122212122000202
^ M1                                            ^ M0
```

Read the result at +216 ticks, after exactly 18 pulse periods.

* For positive i there are `4(i−1)` pulses left, followed by M1.
* For zero i the cut has already consumed 48 trits of R, exposing M0.

The fourth tick after the new cut carries trit 1 on Q or M1, and trit 0
on M0. This makes the second raw site a direct test of the input count.
For a positive count a 354-ray field restores the F terminator in another
240 ticks without changing the number of pulses. The two fields together
give the 632-ray, 456-tick step.

The 48 extra trits on underflow modify the next tape. For an arbitrary
prepared payload s the exact transformed tape is obtained by undoing four
Q pulses and then applying the first 48 trits of R. In the periodic example
its first 32 rays differ visibly. There is no guarantee that another regular
stage follows underflow. This distinction matters when composing the test
with further arithmetic.

## Replay

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo 3
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_visit_quad_meet_echo.py'
```

The first command shows all seven stages from 6 through the underflow at
tick 2956, site −1148. It samples the complete moving pulse histories,
the direct gate cells and the first 32 rays of the following tape. The
counter decoder is diagnostic. The gate values are actual Rule 30 cells.

## Lean entry points

All names below are in
`Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo`.

* [twin](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEcho.lean) certifies
  each field transition and the full R prefix.
* [dec](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoRun.lean) starts
  from either ordinary marker and an arbitrary number of four-pulse groups.
  It proves the exact branch and the two different continuation formulas.
* [panel and period](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoStock.lean)
  establish the common literal western stock.
* [emit, report and renew](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoGate.lean)
  give the ordinary-row gate and positive continuation.
* [orbit, signal and firstLow](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoOrbit.lean)
  prove the entire countdown to the first underflow on one installed row.

This is a moving counter signal. The [408-tick read and selectable clamp](VISIT_QUAD_MEET_ECHO_SWITCH.md)
recover the original count at an earlier cut or cap it at one, with an exact
following tape even at zero.
