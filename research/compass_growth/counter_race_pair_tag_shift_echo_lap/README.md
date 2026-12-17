# A generated writer on every lap

One periodic cyclic tag table has an infinite branch on which
each of an arbitrary number of data letters **appends its own
next writer forever**. On one unedited Rule 30 orbit a raw sample
selects that same letter every lap. Flipping any single cell on
the path between two samples changes the selected bit on all
subsequent laps. The clock remains unchanged.

The alternative input omits one trailing zero. Its ordinary queue
runs dry and site 8 gives an exact alarm. The two inputs have the
same exterior and patch dimensions. The trailing mark controls
termination. The data letters retain arbitrary bits on the
infinite branch and do not decide this alarm.

## Ordinary writes and their children

Write `A=100000`, `P=001000`, `U(0)=A`, `U(1)=P`,
`C(0)=000010` and `C(1)=000001`. The twelve appendants in order
from phase zero are

```
A   A   A   P   AP   PP   ε   A   A   A   ε   ε
```

Each command pops one bit, appends only on a one, and advances
phase by one. Choose r = m+1 independent bits and c pairs with
`c ≥ r+2`. The first r pairs are the successive `C(x) A`.
The remaining c−r are `A P`. Add a single trailing zero only on
the marked branch.

Each initial data pair writes `U(x) P`. The padding writes `A A`.
After 12c commands the optional zero reaches the front of these
generated letters. On the marked branch the six-bit blocks now
begin one position earlier. Each `U(x)` is read as `010000` or
`000100`, so it appends itself at phase 1 or 3. The companion
P writes A at phase 9. After this lap the data pair always
regenerates as `U(x) A` with the same shift.

For bit j, numbered from zero, the initial writer executes at
command `12j+4+x`. On the marked branch the first child is
`12c−4+x` positions behind the new head. Its own high bit and
those of all later children execute at

```
12(ck+j)+1+2x       k = 1, 2, 3, …
```

After each such write the selected high in the new appendant
is exactly `12c−1` positions behind the head. The proofs
[`first_link`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapStart.lean)
and [`lineage`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapRenew.lean)
identify the appended bit and count the subsequent ordinary pops.

Without the zero, phases 0 and 2 both append A. The first r
companions append A too. Padding and all later pairs lose one
letter per pair because phase 6 appends nothing. The queue first
empties after `12(3c+r)` commands.

## Physical contacts

Choose `13(n+1)−2=2c+r`. Put `D=22c`,
`T=22(3c+r)` and `X=44(2c+r)+256+22r+3`. Prepare the
[Echo clock](../counter_race_pair_tag_shift_echo/README.md)
for `92+22(c+r)` ticks. A single strip ends at X, with blank
sites east of it. Its time trace at X includes a gate, the chosen
bit and a zero at `22j, 22j+1, 22j+2` for each j. The extra
three samples at `22r` end the installation.

The first `22m+3` cells back from X return in the east-moving
frame after D ticks. The finite test for that return suffices
for all laps. A power-of-two bound gives a uniform choice
`c = (6r+12)·4096^ceil((22r+3)/12)` for every r.
[`Parse.every_message`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapCode.lean)
recovers all parameters from the ordinary input tape and uses a
period-143 western exterior with fixed phase. All payloads then
work at the same geometry with zero filler.

For every k starting at zero, bit j is the raw Rule 30 value at

```
time   Dk+22j+1
site   X+Dk
```

These are successive points of one right-moving characteristic.
Each receiving site is blank before the right edge reaches it.
[`physical`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapContacts.lean)
links this raw value to the selected writer and its next child.
At fixed site 8 the first `10100101` ends at T+8 and the first
`1111` at T+11 on the unmarked input. Neither word occurs on the
marked input.

A diagnostic flip at time `22j+1+d`, site `X+d`, reverses bit j
on exactly the laps with `Dk ≥ d`. The earlier bits of each burst
are unchanged. No guarantee is made for the later bits in that
burst. [`single_flip`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapPropagation.lean)
and [`insulated`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapClock.lean)
prove the data effect and the unchanged marked clock for all time.
The original transmitting orbit needs no interventions.

## What the observer adds

The fixed alarm uses only site 8. For the optional complete
command readout assume `c ≥ 2r`. A passive cursor starts at X.
Three markers start at X, X−11c and X−22r and advance one cell
east each tick. The cursor waits for the marker from X−11c, then
moves two cells east per tick until it catches the front marker.
The marker from X−22r bounds the data interval. A three-state flag
distinguishes the original, child and all subsequent laps.

The observer buffers nine ticks from the clock and cursor.
Every other first-read pulse reports two blocks of six heads.
The clock polarity gives the shift. The moving samples give
the gate and bit. [`every_tick`, `heads` and `changed_report`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapReader.lean)
prove the complete output schedule, agreement at each pop and
the effect of the intervention on the selected reports. The
formal timestamp is the start of the nine samples. The replay
reports at the end, eight ticks later.

The cursor's fast leg exceeds Rule 30 propagation speed. As a
separate alternative, r probes at `X+t−22j−1` cover every one
of the displayed contacts at speed one. This observation uses
the specified dates. If no probe moves more than one cell east
per tick, r probes are necessary for those contacts. Indeed the
offset of each probe from the right edge is monotone. Seeing
one bit on arbitrarily late laps forces that probe to follow
its ray exactly from its first hit onward. A finite set of
strictly slower probes cannot suffice. The bound in
[`Parallel.sharp`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapParallel.lean)
applies to these contact coordinates only.

This is persistent copying along characteristics. The changing
addresses and the marker comparison belong to the reader.
A stationary data receiver, interactions that compute new
payload values, and feedback from those values into the halt
decision remain open.

## Replay

The [small layouts](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoLapSmall.lean)
also have kernel-checked returns. The two-bit filler before bit
two depends only on bit one. The replay uses the ordinary tag
queue after measuring the Rule 30 orbit to check every popped
bit and its producer.

| Payload | n | c | X | D | Prefix period | First alarm ends |
| --- | --- | --- | --- | --- | --- | --- |
| 0 or 1 | 0 | 5 | 765 | 110 | 2 | 360, 363 |
| 00 or 01 | 19 | 128 | 11655 | 2816 | 8 | 8500, 8503 |
| 10 or 11 | 19 | 128 | 11655 | 2816 | 256 | 8500, 8503 |

Alarm dates in the table use the unmarked input. With marked
`10`, flipping bit one at distance 2817 edits site 14472 on
tick 2840. Its first seven contact values change from `0000000`
to `0011111`. All earlier positions and the clock agree.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftEchoLapSmall
python3 -m research compass_growth_counter_race_pair_tag_shift_echo_lap 1 --laps 100
python3 -m research compass_growth_counter_race_pair_tag_shift_echo_lap 10 --interrupt 1 2817
python3 -m research compass_growth_counter_race_pair_tag_shift_echo_lap 10 --finite
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_echo_lap.py'
```
