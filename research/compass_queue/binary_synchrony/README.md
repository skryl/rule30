# Aligning every Binary queue command to a heartbeat

Choose any odd clock period B and any number h of leading data
addresses. There is a fixed change of sampling times on the **same
Rule 30 orbit** with these properties, for every cyclic tag program
and input supported by the [Binary queue](../../../Rule30/CompassQueueBinary.lean).

* Every command begins at one phase modulo B. A command can occupy
  many beats. It can also take a different number on each visit.
* The program, the full decoded tape, all accepted moves and the
  external reader's reports are unchanged in strobe units.
* At every actual command the first h data taps retain their exact
  physical bit values, after allowing for the shift of the moving
  frame. This includes generated cells. The whole half-line above
  the next tap agrees and stays equal at equal offsets along its rays.

These claims are about the moving Queue and a new schedule for
reading it. They do not assert that a stationary receiver sees
those cells at the new times.

## How it works

Let P be the original period, E the initial age. Find m divisible
by B and equal to 1 modulo 2^(h+1). Start with B−1 and repeatedly
halve it h+1 times, adding B before a halving if the number is
odd. If the final value is a, use m = 1 + a · 2^(h+1).

Read old strobe n at the new physical time

    P · ((m−1)E + m·n).

The start offset uses only the input age and the chosen factor.
The age at command k is E+n = 2^k · (2 · body + 5). Hence the
extra strobe count (m−1)(E+n) is a multiple of 2^(k+h+1). This
is a return time of the entire region above tap k+h+1. The
odd multiplier also preserves all relative tap positions. The
shifted starting row still has a periodic western tail of the
original period and an unchanged program region.

## Why timing alone cannot send a halt signal

Take [Chime](../../watch_head_canal/chime/README.md), B = 13 and h = 5. This
gives m = 65 and period 130. The following are two readings of
one unchanged evolution.

| Decoded tape | Original tick | Aligned tick | Aligned tick mod 13 |
| --- | ---: | ---: | ---: |
| 1 | 0 | 1152 | 8 |
| 0110 | 170 | 12202 | 8 |
| 110 | 182 | 12982 | 8 |

The aligned write gives the exact four bits at sites 12233,
12232, 12230 and 12227. But the physical clock still breaks at
**1169**, long before the aligned write completes. The new initial
head at 1185 cannot influence site 0 in those first 17 ticks.
Changing everything from there eastward cannot affect that break.
Causal dependence needs a separate proof for each construction.

For a positive example of two generated writes at the same phase
with causal checks, see [Beat](../../quick_stop/beat/README.md). For delivery
over variable distances, see [Return](../../watch_head_canal/study_return/README.md).

## Verification

[Clock and rays](../../../Rule30/CompassQueueBinarySynchrony.lean) ·
[Live commands](../../../Rule30/CompassQueueBinarySynchronyLive.lean) ·
[Counterexample](../../../Rule30/WatchHeadCanalChimeSynchrony.lean)

```sh
lake build Rule30.WatchHeadCanalChimeSynchrony
python -m unittest discover -s tests -p test_compass_queue_binary_synchrony.py -v
```
