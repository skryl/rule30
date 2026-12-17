# A stationary, repeating Rule 30 alarm for the four-high code

The [four-high criterion](../overview/README.md) can now run in Rule 30.
A fixed western program reads live contacts, recognizes the four pulse
phases, latches, and repeats a signal at **x = −884**. The theorem covers
unknown elapsed time, every eastern continuation and every possible
starting date of the detector window.

**The connection from the unbounded queue is still missing.** There is
no proof that an initial row can make a moving Walker read drive these
contacts. On the receiver alone, the input is whatever reaches its port.
The fixed-interpreter halting result below assumes a transmitting channel.
This construction does not establish universality.

## What runs on the row

A block lasts 4,194,304 ordinary ticks. The receiver starts in state 0.
A low leaves the state unchanged. A high at a given block phase changes
it according to the following table. State 4 latches permanently.

| Block start modulo 35 | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 26 | 1 | 1 | 3 | 1 | 4 |
| 6 | 1 | 1 | 1 | 1 | 4 |
| 23 | 0 | 2 | 0 | 4 | 4 |
| All other phases | 0 | 0 | 0 | 0 | 4 |

The matched suffix has length zero, one, two or three until a complete
match. Four consecutive highs at phases **26 or 6, 23, 26, 23** set the
latch. Arbitrary silence between highs is allowed.

Each block consists of four 1,048,576-tick subslots. At phases 26 and 6
the focused states visit in the order 1, 3, 2, 0. At other phases the order
is 0, 2, 1, 3. A nonlatched state takes exactly one sample per block. A
newly written state has already had its turn or is the latch, so no later
sample in the block can change it.

At subslot m the contact cells are x = 162, 163, 164 at tick
1,048,576 m + 12,572. A pulse is `a && (b || c)`. The physical state
selects the active contact. No external calculation chooses a sample to
feed back into the row.

| Part of one subslot | Ticks | Purpose |
| --- | ---: | --- |
| [Open gate](../gate/README.md) | 13,054 | Read the focused state, bypass the other four |
| [Apex table](../../../Rule30/TagRelayApexBridgeCompile.lean) | 541,678 | Rewrite and encode for the next focused state |
| Four ordinary returns | 493,844 | Restore the power-of-two clock and permute labels |

The control repeats every 140 subslots. [Lean proves](../../../Rule30/TrackChimeWatch.lean)
that the western half-line is ultimately periodic, independently of the
eastern continuation. The state packet always returns to x = 0.

## What to observe

Scan the single fixed column x = −884, starting at every tick. The
[existing long detector](../../../Rule30/TagRelayApexBeaconLongWord.lean) accepts
one dense 146,969-tick pattern, or just its 379 specified samples. The
short initial word is `0111001`. Another 372 high probes exclude false
starts across arbitrary command boundaries.

A match starts exactly at tick 1,048,576 m + 15,163 when the latch is
already set at the beginning of subslot m. The receiver then repeats
the alarm every 1,048,576 ticks. An observer can miss any finite number
of copies. This does not model damage to the receiver or lost inbound
pulses.

## What the queue must supply

[The contract](../../../Rule30/TrackChimeRoute.lean) permits variable travel
times. Every Walker high must arrive once, in order and at its aligned
phase modulo 35. No extra high may be inserted before latching. The
sender only has to drive the active subslot. At its contact tick, site
160 is low exactly when this slot requests data. A low block requires
a low response only on a request. Bypasses carry unrelated stock bits.

The Walker times are already multiples of 2²². Write δ for the input
phase adjustment from the four-high criterion. A delay of
`(4 * δ) % 35` whole blocks gives the required phase because 2²² ≡ 9
modulo 35 and 4 · 9 ≡ 1. Extra sets of 35 blocks preserve phase.
[The supply theorem](../../../Rule30/TrackChimeSupply.lean) uses **one identical
receiver** for all two-counter programs and inputs to the fixed
eight-phase interpreter, subject to this physical input condition.

## Reproduce

```sh
lake build Rule30.TrackChimeSupply
python -m unittest discover -s tests -p test_track_chime_beat.py
TRACK_CHIME_BEAT_FULL=1 python -m unittest discover -s tests -p test_track_chime_beat.py
```

The full test replays three unedited Rule 30 cones on subslot 139
(phase 26, focus 0). From state 0, zero exterior gives `01010` and holds
state 0. Flipping just initial site 31 gives `01110` and writes state 1.
A latched run reproduces all 379 detector samples and stays latched.
Each replay checks the gate output, table output, final packet and
western continuation after 1,048,576 ticks. The exhaustive subslot test
checks all phases, states and four-bit contact patterns. The proofs
establish the unbounded result.

| Lean entry | Scope |
| --- | --- |
| [Beat](../../../Rule30/TrackChimeBeat.lean), [Slot](../../../Rule30/TrackChimeSlot.lean) | Physical subslot update and exclusion of spurious detector starts |
| [Watch](../../../Rule30/TrackChimeWatch.lean), [Block](../../../Rule30/TrackChimeBlock.lean) | Periodic control, one orbit and retry at all later subslots |
| [Match](../../../Rule30/TrackChimeMatch.lean), [Alarm](../../../Rule30/TrackChimeAlarm.lean) | Every detector match iff four consecutive actual highs have the required phases |
| [Route](../../../Rule30/TrackChimeRoute.lean), [Supply](../../../Rule30/TrackChimeSupply.lean) | Conditional equivalence with fixed-interpreter halting |
