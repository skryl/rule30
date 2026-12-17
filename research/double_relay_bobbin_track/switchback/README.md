# One unguarded bit chooses the next stationary visit

A Rule 30 controller reads **site 224** and returns to the same physical
port. There is no requirement on any site at or east of 224 when it
asks a question. The entire half-line to its west returns exactly.
On the dual program each answer sets the next delay and produces a
single pulse, visible from **site −884 alone**.

| Raw answer | Pulse start after question | Next question after this one |
| --- | ---: | ---: |
| 1 | 46,099 | 86,832 |
| 0 | 89,515 | 130,248 |

[Sync](../../../Rule30/DoubleRelayBobbinTrackSwitchbackSync.lean) proves that a
listener can join at any pulse without knowing the previous dates.
A pulse at t puts the controller back at the input port at **t + 40,733**.
The site's new value alone then chooses the next pulse gap, 86,832 on
high and 130,248 on low. There are no intervening pulses. No clock,
tape length, schedule of inputs or prescribed simulation is needed.

The delay choice is bounded. The proof does not make the contacts
coincide with an external tag computation or supply arbitrary bit
streams from finite patches. Generating unbounded waits on one such
periodic controller remains open.

## Installation and measurement

[Start](../../../Rule30/DoubleRelayBobbinTrackSwitchbackStart.lean) gives the
computable row `install l h b east`. Its pin is b. Its eastern tail is
the arbitrary row east starting at index zero. The entire west depends
only on the two fixed controller labels l,h. For each such choice
[Stock](../../../Rule30/DoubleRelayBobbinTrackSwitchbackStock.lean) proves that
all installations share the same ultimately periodic west, with
preperiod plus period at most 2^147672 + 1. This is an existence bound.
The replay computes just the finite suffix required for its light cone,
without searching for an actual minimum period. With a prescribed
periodic eastern background one can modify any finite input patch.

Use [Long](../../tag_relay_apex/beacon_long/README.md) with 17 blocks. At every tick
check the word `0111001` on site −884 from that tick onward and the 17
additional highs at `PROBES[:17]`. There are 24 samples spanning at
most 6,744 ticks. Matching the full 6,744-bit pattern gives exactly the
same starts. Both measurements finish before the next question in
dual mode. All dates here refer to starts.

## Equal clocks and variable response

[Code](../../../Rule30/DoubleRelayBobbinTrackSwitchbackCode.lean) gives nine
equal-cost programs. Each combines the 13,570-tick
[Diagonal](../../forward_loom/b75_diagonal/README.md) gate with a 29,846-tick
[Bridge](../../tag_relay_apex/bridge/README.md). Five keys and 19 spins suffice for
each bridge. The 43,416-tick slot has three control states.

| State | Label | Gate output | Next slot | Pulse |
| --- | ---: | --- | --- | --- |
| Ask | 6 | 13 on low, 6 on high | Quiet on low, Ring on high | None |
| Quiet | 8 | 11 | l | None |
| Ring | 4 | 5 | h | At offset 15,679 |

[Run](../../../Rule30/DoubleRelayBobbinTrackSwitchbackRun.lean) checks every
possible detector start. [Input](../../../Rule30/DoubleRelayBobbinTrackSwitchbackInput.lean)
cuts directly into Ask at offset 12,996, so that the first live bit is
already present at tick zero. The common 798-cell patch ends at 223.
Its low edge together with the returned west at tick 574 determines
the entire western half-line by Rule 30 left permutivity.

[Loop](../../../Rule30/DoubleRelayBobbinTrackSwitchbackLoop.lean) and
[Delay](../../../Rule30/DoubleRelayBobbinTrackSwitchbackDelay.lean) give these
settings on the same port, clock and measurement.

| Mode | l | h | Physical effect |
| --- | --- | --- | --- |
| hold | Quiet | Ring | The first low gives silence forever. A high starts pulses every 43,416 ticks. |
| poll | Ask | Ask | Read every 86,832 ticks. Pulse exactly 46,099 after each high. |
| rest | Ask | Quiet | As above with an extra quiet slot after each high. |
| dual | Ring | Ask | A low adds a slot before Ring. Every answer has a pulse. |

Replacing any suffix from 224 at a question leaves the controller
ready. In poll and dual mode theorems `causal` and `steer` specialize
this freedom to flipping just the live bit, retaining all subsequent
control laws. On poll, the register also satisfies `Cycle.Active`
starting at the first completed slot boundary.

## Changing a later physical choice

Take dual mode, initial high and a blank eastern background. Changing
**only initial site 229** leaves the first decision intact and changes
the second. A separate experiment modifies the live pin exactly once
at the second question.

| Edit | First three question times and bits | Pulse starts through 239,873 |
| --- | --- | --- |
| None | (0,1), (86,832,1), (173,664,1) | 46,099, 132,931, 219,763 |
| Raise initial 229 | (0,1), (86,832,0), (217,080,1) | 46,099, 176,347 |
| Flip 224 at 86,832 | (0,1), (86,832,0), (217,080,0) | 46,099, 176,347 |

These individual words were checked by direct evolution. The general
response and intervention implications above are proved in Lean.

```sh
python3 -m research double_relay_bobbin_track_switchback --slots 5
python3 -m research double_relay_bobbin_track_switchback --slots 6 --east 00001
python3 -m research double_relay_bobbin_track_switchback --slots 5 --flip 86832
TRACK_SWITCHBACK_FULL=1 python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_switchback.py'
```

The replay follows a single exact Rule 30 cone. It verifies the gate
and bridge labels, checks the 798-cell port at each return, and tests
every complete detector window on the column. The 6-slot replay also
sees the subsequent pulse at 263,179 in the initial-site-229 experiment.
