# One inertial reader and a stationary one-cell STOP sensor

[March](../counter_race_march/README.md) compares arbitrary
natural inputs, halting exactly when **Y ≤ X**. On Y > X the
same Y wave transfers the difference to X and subsequent rounds
double the amount indefinitely. This construction keeps that
16-label source program, its split input fields and its four-cell
physical detector. It replaces the blind walker with a straight
coordinate frame, using **one unbounded reader position**.

A second detector watches just **site 7 on every ordinary tick**
from the initial row. It stores eleven previous bits and finite
control. Its single report coincides with the precise source STOP,
including a diagnostic run with an extra unit inserted at any
growing return. Neither the reader state nor the launch time is
supplied to this detector.

## A comparison with the preceding period

The [Ash](../../hidden_tile/ash/README.md) idea of comparing successive periods
also applies here. Let a mismatch be a bit on site 7 that differs
from the one eleven ticks earlier. Ignore the first eleven ticks,
which fill the delay line. On the first mismatch, check again two
ticks later.

| First mismatch D | Mismatch at D+2 | Action |
|---|---|---|
| 858Y+13, when Y ≤ X | Yes | Report at D+13 and retire |
| 858X+51, when X < Y | No | From D+20 on, report the first mismatch and retire |

These dates are predictions. The controller sees only the XOR of
the present and delayed bits. It counts down the fixed delays
after the observed mismatch.

On the Y-first branch, a sharper five-cell description of the
incoming wave fixes the readings at relative ticks 12, 13 and 15.
The report at 858Y+26 coincides with the first stationary `0011`
on sites −2 through 1.

On the X-first branch the shield stabilizes at 858X+60. From
then on both site 7 and site 8 repeat after eleven ticks. The
proof covers every possible upper continuation of a high shield.
The first comparable pair of stable site-7 samples ends at D+20.
The column observer and the four-cell detector are both silent
forever on this unedited branch.

## The same table with a straight reference line

The instruction reader begins at physical site zero. A 25-tick
startup precedes CHECK_Y. CHECK_Y and CHECK_X observe sites 2
and 4 on the same stationary dates as March. After the observed
X zero at T = 858X+52, the reference frame moves west one third
of a site per tick forever. There are no further start, rest or
reset commands.

At physical reader position r the stored integer is

    u = 3r + a − 2

where a is zero before release and the elapsed time since release
afterward. A westward tick adds −2 to u. An eastward tick adds
4. The western zero test is the single comparison u = 0.

To define the local field supplied to this reader, replace each
cell by three adjacent copies. At coordinate i the panel contains
the physical site floor((i+2−a)/3). Before release update the
panel by applying the Rule 30 local rule to offsets −3, 0, +3.
After release the offsets are −4, −1, +2. The panel then
advances autonomously in this fixed frame. `Stride.exact` proves
agreement with the ordinary Rule 30 row after each tick. The
finite control retains no elapsed time. All reader movements
correspond to physical speed at most one.

This frame is an external coordinate convention. In the original
laboratory coordinates its zero comparison is a test against the
line 3r + a = 2. The orbit supplies no localized westward particle
on this line. The one integer position is still unbounded.

## Motion after the first comparison

For X < Y let q = Y−X. CHECK_X sends the reader one site west.
At T+1 the reader is at −1 and samples the X-zero write on site
3 for FIRST_PUT. It now moves east. For i = 1 through q it reads
the Y front at site 286i on tick T+286i−23. The local tap is 25
sites east of the reader. Every positive test leads to a credit,
with the final zero followed by 25 ticks east. At T+2+286q the
registers are (q,0) and u = 1144q.

The initial WEST spends 572 ticks per successful X debit with
two INC Y instructions. Later WEST passes spend 286 ticks per
unit. EAST spends 286 ticks per pair of Y debits with two INC X
instructions. The zero instruction in either direction walks
the first eleven ticks of the following leg. A finite flag
shortens the first successful group in that leg by eleven ticks.
On the first EAST pair the read offset is −3 in place of +8,
so both raw sites remain the intended ones.

For m = (Y−X) 2^j, beginning with j = 0, the two turning points
are as follows.

| Test | Tick | Physical site of reader | u | Registers |
|---|---:|---:|---:|---|
| WEST zero | T+2+858m | −286m | 0 | (0,2m) |
| EAST zero | T+2+1144m | 0 | 1144m | (2m,0) |

Every positive pair of EAST and HALF debits uses consecutive
raw bits 1 and 0. On reaching the origin EAST reads site 8 as
zero and begins the next westward pass.

## Changing the decision at a return

At any of these EAST zeros, change only site 8 to one. This
represents one extra Y unit at that source state. The unchanged
observer sees 1 on EAST and a newly written 1 on HALF one tick
later. The zero edge of HALF leads to STOP at +2. At precisely
that tick site 7 first breaks the eleven-tick comparison after
the grace period. Site 8 already broke it on the edit tick.
The original four-cell pattern first appears at +16.

For X = 1 and Y = 4 the column first disagrees at 909 and is
quiet at 911. The first three EAST returns are 4,344, 7,776 and
14,640. An edit at the third one gives STOP and the column
report at 14,642. The first `0011` is at 14,656. With X = 2 and
Y = 1 the first two mismatches are 871 and 873. Both detectors
report at 884 with no edit.

The inserted unit is a causal diagnostic. The initial split
inputs never generate it on their own. The growing orbit still
needs an external unbounded position to trace every instruction.
The single-column halt observer is finite and independent of that
position. The result covers this specific program. A general
compiler and universality remain open.

## Verification

Import `Rule30.CompassGrowthCounterRaceStrideReport` and open
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride`.

| Theorems | Scope |
|---|---|
| `exact`, `speed_limit`, `progress` | Frame, motion and bounded countdown |
| `paired`, `collecting`, `westVisit`, `eastVisit`, `growing` | The actual reader through every transfer |
| `Trail.read`, `Trail.inside`, `Live.next` | Unique source sequence with no skipped visits |
| `simulation`, `realizes` | Positive-duration simulation with the four-cell detector |
| `stable`, `repeats`, `march` | Both stationary columns and the original March schedule |
| `ordinary`, `correct` | All natural inputs and the site-7 controller |
| `redirect`, `arbitrarily_late`, `live` | One changed input unit, both decisions and both reports |

```sh
lake build Rule30.CompassGrowthCounterRaceStrideReport
python -m unittest discover -s tests -p 'test_compass_growth_counter_race_stride.py'
python -m research compass_growth_counter_race_stride 2 1
python -m research compass_growth_counter_race_stride 1 4 --index 2
python -m research compass_growth_counter_race_stride 1 4 --index 2 --flip
```

The replay evolves the panel and an independent copy of the
ordinary row. It checks every instruction and every physical
detector tick. The selected return index controls only the
replay horizon and optional edit. Tests also compare the entire
sequence of PC transitions with the original two-position reader.
