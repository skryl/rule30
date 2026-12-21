# A three-bit accumulator on the 116-tick clock

The [second digit stage](CARRIER29_RIM_QUARTER.md) reacts to a count
`k` and a phase switch `d`. Here the same clock repeatedly adds to a
stored integer. The arriving marker then combines two digits from the
count with a digit of the stored result. Its high bit goes on to control
another cell at least three times.

## Arithmetic

Set the initial register `w` to any integer in 0 through 7. Write

    q = ceil(k/2)
    L = floor((q + d)/2)
    e = (q + d) mod 2

For each of the L full periods, one physical increment changes the
register from `u` to `(u+1) mod 8`. At the marker its value is
`u = (w+L) mod 8`. Eight ticks later the register reads

    if (k is odd or e = 1) and (u & 2) = 0
        u XOR 4
    else
        u

The register is a pattern on nine adjacent rays. With `n` the
accumulator port, ray `j` is at site `t − n − j` at tick `t`. Rays
1, 2 and 8 carry the three actual binary digits from least to most
significant. For the empty preceding program the port is
`2 + 715·length + 9717`. The first register sample is at tick
`6 + 488·length + 6980 − 58·d`. The next samples occur 116 ticks
apart. The two sites immediately east of ray 0 show `00` on those
samples until the marker. The register patch is prepared from the
initial value, the phase and the input length. It is independent of
the number of ones in the input.

## What consumes the result

Write `x[j]` for a bit on ray j. Rule 30 itself gives

    x[9]' = x[9] XOR (x[8] OR x[7])

Whenever `x[7] = 0`, ray 9 takes the current high bit by XOR. At
least one such update occurs in each age range 8–11, 12–14 and
15–16 inclusive, with the marker at age zero. Invert just ray 8 at
age 8. Every one of those writes changes. All cells farther east in
the moving frame are unchanged. The high bit can evolve between
writes, so the three updates need not have the same value.

The proof works after any preceding `Select.Word` computation.
[Echo.live](../../../Rule30/LampStopCarrier29RimQuarterEcho.lean)
gives the accumulator on a finite patch between a blank western half
and the 35-site eastern background. The stepwise laws are
[Active.add and Active.update](../../../Rule30/LampStopCarrier29RimQuarterAccumulator.lean).
[Active.causal](../../../Rule30/LampStopCarrier29RimQuarterConsume.lean)
gives the one-cell test. Echo.writes extends it to every return of
this moving strip. If N is the ray index `n`, a common return period
is `29 · 2^(N+27)`. Each additional ray at worst doubles the period
because its update is XOR with a signal determined entirely to its
east. [The period proof](../../../Rule30/LampStopCarrier29RimQuarterRepeat.lean)
uses this upper bound and does not need the shortest period.

This establishes reuse of the updated bit for an unlimited number of
writes. The guaranteed long returns replay a finite computation.
The accumulator alone has eight states, and its taps move with time.
A sequence of fresh operations on a retained unbounded number and
an unscheduled stationary alarm remain open.

## Replay

```sh
python -m research.general.lamp_stop.carrier29_rim_register 11111 1 7 --edit
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_register
```

The example increments 7 to 0 and then to 1. At tick 9600 the
marker arrives. The arithmetic changes 1 to 5. The optional second
run flips only the freshly computed high bit at tick 9608. Writes
at ages 8, 12, 14 and 16 change from 1, 1, 0, 0 to 0, 0, 1, 1.
The runner locates the first marker in the raw trace to schedule
that comparison. It simulates the initial writes. The unbounded
repetition claim comes from the period proof.

[An extended eleven-ray register](CARRIER29_RIM_DUET.md) adds
conditional two-bit arithmetic at every fourth period and can drive
a stationary zero alarm while preserving the remaining count.
