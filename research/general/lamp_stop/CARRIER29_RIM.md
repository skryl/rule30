# A stationary first-arrival detector for an unbounded count

[The 29-tick register](CARRIER29_COUNTER.md) stores an integer as a delay.
One physical control cell decides whether to launch a pulse. As the pulse runs,
each independent input slot adds 29 ticks for a one. This construction divides
that delay by two, leaves the quotient in the timing of a westbound wave and
puts its low digit on a cell. A fixed spatial pattern detects the first arrival
on the original Rule 30 orbit.

Two things are separate. The input control decides whether the detector ever
fires. The computed count decides the first arrival's date, position and
payload. A payload of zero still arrives. These results do not give an
unbounded machine that decides for itself whether to halt.

The [58-tick carrier theorem](CARRIER29_RAIL_LOCK.md) proves that
if the first 884 rays return, their first 293 bits are forced.
A finite patch shows that 883 rays are insufficient.

## From a number to a wave

For an input of length `N` and weight `k`, the encoder adds five constant zero
slots. They lengthen the pulse to 121 trits without changing the count. A
1,835-site strip converts it into one of two active outputs. Its initial phase
uses only `N`. Beyond it, identical 293-site plates repeat with a phase advance
of nine modulo 58, giving a spatial period of 16,994. The east period is 35.

The following formulas use the translated board in
[Station](../../../Rule30/LampStopCarrier29RimStation.lean). The first normal
departure on plate boundary `j` occurs at

```
T = 3892 + 488 N + 58 floor(k/2)
t = T + 223 j
x = T + 2 - 70 j
```

The pair at sites `x,x+1` is nonzero. Its first bit is
`1 XOR (k mod 2) XOR (j mod 2)`. Increasing `j` moves the pulse 70 sites west
in 223 ticks. The proof in [Wave](../../../Rule30/LampStopCarrier29RimWave.lean)
continues indefinitely. One of the two outgoing words has only its first trit
certified on alternating plates. A second, two-plate certificate closes the
recurrence without assuming its unknown suffix.

## Detecting arrival from one row

At offset `d`, look for two conditions simultaneously.

* The pair at `−d,1−d` differs from `00`.
* The 14 cells from `−307−d` through `−294−d`, in increasing site order,
  contain `10111011011011` (hex `2edb`).

This test needs no tick number. The 14 bits lie in untouched stock ahead of
the incoming marker. [Mark](../../../Rule30/LampStopCarrier29RimMark.lean)
verifies their uniqueness among 16,994 phase and offset combinations by
bit-parallel comparison. [Look](../../../Rule30/LampStopCarrier29RimLook.lean)
uses this to prove silence through every earlier tick, including startup. On
the dormant input the detector stays silent forever. After an active first
hit we make no assertion that this pattern can never reappear.

The least `j` with `T+2−70j ≤ 0` determines the first hit. Its offset
`d = 70j−T−2` is even and lies between 0 and 68. One fixed bank of 35
patterns therefore suffices. In fact

```
d = (26 + 2 N + 12 floor(k/2)) mod 70
```

[Code](../../../Rule30/LampStopCarrier29RimCode.lean) shows that for two
copies of the input the position and first bit determine the original tally
modulo 70. The output table needs only the original width modulo 35.
[Fixed](../../../Rule30/LampStopCarrier29RimFixed.lean) supplies an optional
length-only zero extension for a single output table and identical absolute
exterior phases on all lengths.

To use one sensor permanently at `d=0`, take 70 copies of the input, one
extra independent bit `b` and 21 zero slots. For original length `n` and
weight `h`, [Parity](../../../Rule30/LampStopCarrier29RimParity.lean) proves
the first hit at `61235 + 142984 n + 8497 h` with site zero equal to
`b XOR (h mod 2)`. Again the detector itself needs no time input. Padding
the original word to a multiple of 29 before replication fixes the absolute
phases of both exteriors.

## Recurring breaks

There are also two constant-size comparisons. Either compare sites 0 and 1
to themselves 16,994 ticks earlier, or compare them to sites −58 and −57
at lag 58. Both remain locked forever on a dormant board and break
arbitrarily late on an active board. If either comparison became permanently
locked, left-permutivity would propagate agreement to every position farther
west, contradicting the recurring departures. See
[Alarm](../../../Rule30/LampStopCarrier29RimAlarm.lean) and
[Board](../../../Rule30/LampStopCarrier29RimBoard.lean).

## Replay

After building `orbit_fast`, run

```sh
python -m research.general.lamp_stop.carrier29_rim 1010
python -m research.general.lamp_stop.carrier29_rim 1010 --idle
python -m research.general.lamp_stop.carrier29_rim 1010 --twice
python -m research.general.lamp_stop.carrier29_rim 1010 --index 1
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim
```

The AVX-512 replay scans the same stationary windows every tick up to a
length-only bound. For `1010` the first hit is at tick 24,857 and offset 46,
with a zero bit. The optional intervention changes a generated zero at the
second slot. It flips that first bit to one without changing the date or
position. This last test is a separate edited simulation. The marker theorems
above concern ordinary, unedited dynamics.

## After register computations

[Choice](CARRIER29_RIM_CHOICE.md) connects an arbitrary finite register
program to a fixed detector and excludes earlier matches.
[Return](CARRIER29_RIM_RETURN.md) sends a computed decision straight to
another count operation on the same orbit.
[Controlled carry](CARRIER29_RIM_ADJUST.md) keeps the magnitude in the
outgoing signal while optionally rounding an odd count up to even.
