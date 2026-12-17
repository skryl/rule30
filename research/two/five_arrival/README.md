# A measured magnitude sets the duration of the next countdown

One fixed 7,567-cell prefix couples a Compass record to a signed
operation. For every n≥0 take the encoded magnitude
c = max(0, 576n−8). A positive record contributes n full countdown
passes before the signed unit write. A zero record triggers the write
at the first opening. The prefix depends only on the two-bit operand
and direction. It accepts every admitted n, with arbitrary cells above
the end of the record.

Import `Rule30.TwoFiveVelocityPulse`. Names below are in
`Rule30.Two.Feedback.Five.Arrival`.

## Direct interface

Place [a Compass record](../../compass/overview/README.md) at physical site zero.
On sites −7567 through −1 use `control p u v`, where B=u+2v and
p selects increment or decrement. Outside the record and prefix all
cells are free. At opening i, 0≤i≤n, add 129280i to both the tick and
the physical site in this table.

| Measurement | Tick | Site | Value |
|---|---:|---:|---|
| B before | 704 | −6863 and −6862 | B |
| Trigger | 6591 | −960 | [i=n] |
| B after | 6602 | −965 and −964 | B + (2p−1)[i=n] mod 4 |

The lower site of a pair is the high bit. The trigger stays on ray
−7551. This is a sampled statement, with no claim about off-clock
values. [`Tap.command`](../../../Rule30/TwoFiveVelocityStrike.lean) proves
all three reads in one Rule 30 evolution.

The control holds stock on sites −7550 through −1. On sites −7567
through −7551, invert the desired 17-bit signed header through
680 ticks against this stock. At tick 680 a positive front has
advanced 68 steps of nine rays, reaching exactly the input contract
of [the geometric counter](../../double_tape/geometric/README.md) with n passes
left. The zero front travels differently. After 160 steps of 47 rays,
30 more ticks produce the required arrival. The [finite check](../../../Rule30/TwoFiveVelocityArrival.lean)
covers all eleven allowed front contexts and both values of the next
cell. The first 19 rays of the collision suffice for the signed write.

## Live arithmetic source

[`metered`](../../../Rule30/TwoFiveVelocityDuration.lean) takes any finite
sequence of guarded operations. Its actual last bit b selects how
much [Compass growth](../five_velocity/README.md) occurs over a fixed
interval of c steps. With b=0 the magnitude remains zero. With b=1
it passes through 1, …, c. The measured count then drives the signed
gate on this same trajectory. With n>0 the two possible trigger dates
are separated by 129280n ticks.

For a sequence of duration T and width W, the trigger at opening i
is sampled at the following tick and site.

```
tick = T + 472320n + 109 + 129280i
site = T − W − 69120n − 65 + 129280i
```

[`arithmetic`](../../../Rule30/TwoFiveVelocityPulse.lean) takes one
[conditional subtraction](../five_rearm/README.md) of arbitrary width.
The final borrow starts the growth. The physical rule then executes
the signed update at i=0 if the borrow is low, or i=n if high.
The initial patch has blank tails and its two versions differ at
the single guarded input bit. Its negative extent is W+7710+940c.

The direct reader accepts a scaled family of spatial magnitudes.
The live source constructs two alternatives per chosen scale n.
It still needs a mechanism to return an arbitrary changed magnitude
to another such instruction indefinitely.

## Verification

```sh
lake build Rule30.TwoFiveVelocityPulse
python3 -m unittest discover -s tests -p test_two_five_arrival.py -v
```

With `orbit_fast` and `preload_fast` built, the tests include the
following single-cone replays. Both use an identical lower tape.
A diagnostic flip at the borrow reverses the measured duration.

```python
from research.two.five_arrival.two_five_arrival import replay
from research.two.five_rearm.two_five_rearm import Command

commands = [Command(0, 3, 0)]
for bit in (0, 1):
    borrow, magnitude, openings = replay(1, 1, 0, bit, commands)
    print(borrow, magnitude, [(o.tick, o.site, o.after) for o in openings])
```

```text
1 568 [(478426, -68656, 1), (607706, 60624, 0)]
0 0 [(478426, -68656, 0)]
```
