# An ordinary Rule 30 clock controls fixed mirror stops

[Brake.alarm](../../../Rule30/PentaMirrorBrakeFixed.lean) retains the fixed
[mirror](../mirror/README.md) machine's halt test and its recurrence with
the moving color track removed. One independent Rule 30 row advances
every tick. Static gates read it at the stops and decide when the mark
can leave. The row's evolution is completely unmodified. The gates,
moving mark, signal lanes and input operation on the main row remain
auxiliary. The clock carries no information about whether a computation
halts.

## One clock for every stop

Repeat the 29 bits of 302793085 in increasing site order, low bit at
site zero. In 2,706 ticks this row returns shifted 18 cells west.
Its exact temporal period is **78,474**. The [period proof](../../../Rule30/PentaMirrorBrakePeriod.lean)
uses one differing bit for each of the five maximal proper divisors.
Every 29-cell window determines the current row. All ticks in any one
brake interval are therefore distinguishable by a radius-14 read.

The mark moves monotonically, visiting each site once. Let P = 69,537.
It starts at the origin, waits eight ticks, then approaches successive
stops. Stop k has fixed position x and entry time t.

```
a = PD(N + k)
b = Pk + 8 + (k mod 2)
x = (a − b)/2
t = (a + b)/2
```

Each stop stores two static 29-bit references. The first matches
the local oscillator window at t. It reflects the current signal on
even stops and the previous signal on odd stops. The second matches
the window at t + 69,538 on even stops or t + 69,536 on odd ones.
It lets the mark resume motion. Other phases hold it still. At the
origin the corresponding two phases are 0 and 8, with no reflection.
All other sites let the mark pass. The update takes no time argument.
Every visit ends before either reference could recur. The clock may
keep repeating before and after a visit because neither gate acts
without the mark.

## The universal installation

[Brake.shape](../../../Rule30/PentaMirrorBrakeFixed.lean) computes D = 9,922,320
and N = 496,116. Both are fixed. The first stop lies 171,152,172,893,538,716
sites east of the pin. Thereafter the static field repeats with a
period of 54,144,572,084,081,622 sites. These numbers give a finite
description with a very large spatial period. The program and input
affect only a finite preload on the return lane.

[Brake.exact](../../../Rule30/PentaMirrorBrakeLane.lean) proves the return law
for every input trace. [Brake.identical](../../../Rule30/PentaMirrorBrakeFixed.lean)
includes the preload and equates the joint evolution to the earlier
fixed mirror on the main row, mark and data lanes.
[Brake.ordinary](../../../Rule30/PentaMirrorBrakeFixed.lean) identifies the
independent clock with its unassisted Rule 30 trajectory at every tick.
The fixed halt alarm is on the assisted main row.

## Replay

```
python -m research penta_mirror_brake 10011
python -m unittest discover -s tests -p test_penta_mirror_brake.py
```

The small replay evolves the actual 29-cell clock and marker one
tick at a time. It evaluates the signal lanes along their straight
paths. The tests compare three complete small examples to the moving
color version, then check every gate decision of the first full-size
visit using the exact periodic orbit.
