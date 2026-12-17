# Two writes to one cell control a stationary alarm

On the [Quick clock](../lamp_loop/README.md), every low alarm from
tick 23 onward depends on **two changes at site 5**. The first enables
a later comparison. The second supplies the new bit. Rule 30 keeps
the previous bit at site 4 beside it. Eight ticks later the stationary
alarm sees `000` at sites 0 through 2 and the next instruction is
delayed.

The [all-hit theorem](../../../Rule30/LampTwiceResult.lean) covers
every ready input, including recovery rounds. There is no deadline.
Every 1,208 consecutive ordinary ticks contain a start of the
experiment described below. The right edge continues to grow by one
cell per tick for finite words ending in a one. The theorem concerns
the region near the clock. It does not establish random access to
the growing region or a test for program termination. In this family
a low alarm is compulsory.

## What the physical gate reads

For a row at any tick t, let u(i) be its bit at site i. The gate
is enabled exactly when all the following hold.

* u(0) is zero.
* u(3) is one.
* At least one of u(4) and u(6) is zero.

When enabled, u(4) is the value that **site 5 had one tick earlier**.
This identity follows from [two local updates](../../../Rule30/LampTwiceGate.lean).
An alarm occurs at t + 8 exactly when the gate is enabled and
u(4) differs from u(5). The [advance warning](../../../Rule30/LampTwiceWarning.lean)
therefore reads five simultaneous sites and requires no clock, history
or stored bit. The [lower bound](../../../Rule30/LampTwiceBound.lean)
rules out four arbitrary fixed sites for this exact eight-tick forecast.

On any enabled row, even one with no upcoming alarm, changing just
site 5 reverses the result. The [physical output](../../../Rule30/LampTwiceControl.lean)
includes a high register pair at t + 1, a NAND instruction at t + 2,
the gate at t + 8 and the resulting register pair at t + 9. When the
two values agree the next instruction arrives at t + 10. A difference
delays it until t + 18.

## Why the two changes matter

Measure time from the round boundary 23 ticks before a low alarm.
There are two relevant writes to site 5. The first is at tick 1, 3,
4, 5 or 7. The second is at tick 15. At both writes the actual value
differs from its value one tick earlier. The [choice of the first
write](../../../Rule30/LampTwiceRun.lean) is available before it occurs.
With an initially low pair the choice uses sites 4, 5, 6 and 8 at
tick zero. With a high pair it uses sites 2, 3, 5, 6, 8 and 10 at
tick two. This stronger choice can differ from the one for the
[single-write experiment](../lamp_fifth/README.md).

Only the last line of the following table is the unedited trajectory.
The other lines are separate comparisons. At each of the two dates
they assign either the old or the new bit from the **actual** history.
All other cells evolve unmodified. In particular, the second assignment
may already be present after the first substitution.

| First assignment | Second assignment | Gate enabled at 15 | Alarm at 23 | Pair at 24 | Next start after 17 |
| --- | --- | --- | --- | --- | ---: |
| old | old | no | no | `11` | 25 |
| old | new | no | no | `11` | 25 |
| new | old | yes | no | `11` | 25 |
| new | new | yes | yes | `00` | 33 |

Thus the alarm computes a conjunction of the two choices to retain
the new values. The actual bit values can have either polarity.
The first assignment controls the three-site test on sites 3, 4
and 6 at tick 15. Both assignments leave the intervening register
pairs at 8 and 16 unchanged. The earlier pair can be `00` and the
later one is `11`. The real detector takes no instructions from the
comparison experiment and performs no substitutions.

The [parallel check](../../../Rule30/LampTwiceChoice.lean) verifies
the first choice across the complete 21-cell dependence cone. Of
120,864 ready prefixes leading to this alarm, the replay selects
ticks 1, 3, 4, 5 and 7 for 4,608, 13,824, 32,448, 24,032 and 45,952
prefixes respectively.

## Empty payload

Start with the periodic western clock and just two positive ones at
sites 1 and 2. On tick 7 the gate is enabled but site 5 has not
changed, so there is no low alarm at 15. For the first alarm at 23,
site 5 changes from one to zero at 5 and from zero to one at 15.
Putting the old one back at 5 closes the gate at 15. Keeping both
changes gives a low result and the next start at 33.

The alarm at 79 follows an earlier alarm at 63. Its two changes
occur at 60 and 71. All four comparisons preserve the register pairs
`00` at 64 and `11` at 72. Only the unedited values give the low
alarm at 79 and delay the next start from 81 to 89.

## Replay

From the repository root, run the following commands. The full-cone
check uses scalar word updates. The separate trajectory tests inspect
literal windows of the ordinary Rule 30 evolution.

```sh
python -m research.general.lamp_twice.lamp_twice --exhaustive
python -m research.general.lamp_twice.lamp_twice --word 312 --through 300
python -m unittest tests.python.general.test_lamp_twice -v
lake build Rule30.LampTwiceResult
```
