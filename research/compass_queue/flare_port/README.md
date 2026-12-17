# A recurrent entrance for the fixed Flare detector

Install the [Flare](../flare/README.md) wall at a = 9+13n,
with n ≥ 0. The sites below a follow the period-143 background
with phase 47 at a. At sites a through a+8 install `000111100`
in increasing order. Every cell at and above a+9 is free.

Watch a−6, a−3, a+9 and a+10 for **four simultaneous zeros**.
The first such pulse and the first `0011` at sites −2 through 1
are equivalent, with the output arriving **31+26n ticks later**.
If the pulse never occurs, the alarm never fires. Both tests make
sense on every ordinary tick. No clock, bound, later edit or
observation of Queue commands is used to decide the alarm.

## The two-cell input

Before the first pulse the two lower cells are both zero exactly
at ticks 11j+9. The two upper cells can be zero together at other
times. Those contacts do not count. At the qualified ticks, only
a pair of lows succeeds. Either isolated low is rejected.

The proof follows a correlated set of sixteen-cell prefixes. At
each phase the first five match the wall, so eleven cells index
the table. Both possible high extensions are checked at every
ordinary step. At tick 11j the nine-bit word, packed with the
lowest site first, has only three possibilities.

| Word | Bits at a+7, a+8 | Effect |
| --- | --- | --- |
| 120 | `00` | Wait |
| 504 | `11` | Wait, using the retained correlation |
| 376 | `01` | Start the return |

The first `01` occurs two ticks after the first four-zero pulse.
The inner `11` veto can only occur at j = 1. The only initial
sixteen-bit words producing it are `0x7078`, `0xb078` and
`0xf078`. At all later contacts before the first release the
high bit at a+8 alone suffices to detect it.

The inner test also works with only `00011110` installed. This
allows `01` immediately at tick zero. A launch then reaches the
detector at tick 29+26n. Each older armed contact contains the
nine-bit entrance one spatial period below it. The lower inner test
fires 26 complete waits after the upper first low.

## A physical NOR on each rejected wait

There is a stronger statement about changing the input. Consider
the row at tick 11j+10 after an unsuccessful test at tick 11j+9.
Except for j = 0 on the three exceptional words, the entire half
line below a+8 agrees with the wall at that phase. Replace the
upper part from a+8 onward with **any** continuation. Counting
from that row, the following rule holds.

| New bits at a+8, a+9 | Result |
| --- | --- |
| `00` | First `0011` after exactly 30+26n ticks |
| `01`, `10` or `11` | Restore the nine-bit entrance after one tick. Any first alarm takes at least 41+26n ticks |

Here Rule 30 computes the NOR of the two free bits at a+8 because
their left neighbor is one. This test has no restriction on the
remaining upper bits. The replacement is a separate experiment.
The unedited trajectory supplies all the original contacts.

The distinction between prediction and intervention matters.
The two zeros at a+9 and a+10 on the preceding tick predict a
pulse on an ordinary orbit. For the Switch input `1`, changing
either one at that pulse still leaves the first alarm at 1921.
The NOR guarantee concerns the next tick of a *rejected* wait.

## Generated Queue marks and false contacts

The [Switch encoder](../flare_switch/README.md) has the
nine-bit entrance at a = 9, with no exceptional word. Its source
uses appendants `1`, empty, and `01`, and marks a one at phase 1.
Put t = 3(m+1). The first pulse and alarm times are exact.

| Input | First marked step | First pulse | First alarm |
| --- | --- | --- | --- |
| Empty or `0` | Never | Never | Never |
| `1` | 1 | 1890 | 1921 |
| `101 (101)^m 0` | t+1 | 394+209t | 425+209t |
| `001 (101)^m 1` | Never | Never | Never |

On every negative input in the table, sites 18 and 19 are both
zero at *every* tick congruent to 5 or 8 modulo 11, forever.
The lower pair excludes those contacts. Every rejected wait
supports the free NOR experiment at sites 17 and 18. This holds
for all j on each negative and at least the first 35+19t waits on
each long positive. Both long families make m+1 earlier pair
writes. The negative Queue keeps executing indefinitely.

The entrance theorem applies to arbitrary continuations without
specifying a first-pulse time. The connection to generated marked
heads above uses the prepared Switch families and their existing
one-use keys. It does not establish a detector for all tapes or
all cyclic programs.

## Checks

```sh
make orbit_fast
python3 -m research compass_queue_flare_port --count 32
python3 -m unittest discover -s tests -p test_compass_queue_flare_port.py
lake build Rule30.CompassQueueFlarePortControl
```

The [replay](compass_queue_flare_port.py) samples the fixed
detector and entrance at every tick. At m = 32 the positive run
blocks 3,832 raw contacts, first accepts at 21,085 and first
reports at 21,116. These are finite cone checks. Infinite rejection
uses the proof. The [tests](../../../tests/python/compass_queue/test_compass_queue_flare_port.py)
also reconstruct the finite invariant and exercise all NOR inputs.
A free suffix example, the packed seed `0x10678` with blank tail,
rejects 91 consecutive isolated lows at the qualified ticks before
producing its first pulse at 1010.

All names below start with
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port`.

| Lean modules | Principal results |
| --- | --- |
| [Mask](../../../Rule30/CompassQueueFlarePortMask.lean), [Ready](../../../Rule30/CompassQueueFlarePortReady.lean), [Run](../../../Rule30/CompassQueueFlarePortRun.lean) | `Waiting.later`, `firstLow`, `time`, `exact` |
| [Outer](../../../Rule30/CompassQueueFlarePortOuter.lean), [Trace](../../../Rule30/CompassQueueFlarePortTrace.lean), [Pulse](../../../Rule30/CompassQueueFlarePortPulse.lean) | `Rest.time`, `relayDouble`, `Rest.delay`, `Rest.alarm` |
| [Switch](../../../Rule30/CompassQueueFlarePortSwitch.lean), [Result](../../../Rule30/CompassQueueFlarePortResult.lean) | `contacts`, `live`, `off`, `marked`, `arbitrarilyMany` |
| [Veto](../../../Rule30/CompassQueueFlarePortVeto.lean), [Pin](../../../Rule30/CompassQueueFlarePortPin.lean), [Control](../../../Rule30/CompassQueueFlarePortControl.lean) | `once`, `single`, `Pin.response`, `replace`, `runUp`, `runOn`, `testUpper` |
