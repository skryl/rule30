# A stationary receiver that can keep listening or switch itself off

The receiver uses one western program for every eastern input. It has no
preset last sample. Every 10,080 ticks it can read six live cells, ring,
continue listening or switch permanently to sleep. Sleep suppresses every
later alarm for **any** eastern continuation.

On the [Refrain](../../watch_head_canal/refrain/README.md) singleton experiment, two
physical launches of `0110` and two contacts occur on one Rule 30 orbit.
The first contact keeps the receiver listening. The second rings. Flipping
the initial input at site 54 gives a control run that sleeps forever
after the second contact. Lean checks both outcomes and every possible
alarm start until the first positive hit, including all starts on the
infinite negative run.

This addresses the false positive at the third contact in
[Ladder](../bell110_ladder/README.md). It establishes a
singleton case. The [Bobbin](../bell110_bobbin/README.md)
empty input below shows why a general halt detector still needs a
different interface.

## Physical layout

Write each word from lower to higher site, low bit first. The nine cells
at −9 through −1 start as `000000001`. Sites 0 through 21 contain
`0111000000100000010000`. Sites 22 through 62 contain the 41-bit word
`0x1ae871ea6a1` with bit 32 set to the input. The east beyond 62 is
blank. The west below −9 has a fixed, ultimately periodic continuation
proved in [Deck](../../../Rule30/ForwardLoomBraidBell110LatchDeck.lean). The
runner constructs just enough of that continuation to replay the
requested horizon.

Each listening lap starts at a multiple of 10,080. At offset 10,055,
the 14 sites −8 through 5 hold command 1666 and sites 6 and 7 hold
`01`. The next six sites at 8 through 13 hold a live word of value
`v`. At offset 10,063, sites 0 through 7 contain the selected byte.
The same 17-tick sender consumes it on every lap.

| Condition at contact | Byte | Result at the next lap |
| --- | ---: | --- |
| Bit v in `0x0110011001101110` is set | 48 | Ring |
| Bit v in `0xa8a8a8a8a8a8a8a8` is set | 0 | Sleep |
| Any of the other 31 words | 176 | Listen |
| Already asleep, sites 6 through 13 are `11101010` | 128 | Stay asleep |

The masks are a compact summary of the local Rule 30 truth table. No
external controller applies them. [Gate](../../../Rule30/ForwardLoomBraidBell110LatchGate.lean)
and [Transition](../../../Rule30/ForwardLoomBraidBell110LatchTransition.lean)
verify the table against every required eastern completion.
[First](../../../Rule30/ForwardLoomBraidBell110LatchFirst.lean) proves that a
ring at contact k, numbered from zero, after k listening results gives
the first alarm at `10080*(k+1)+1321`. Both detectors agree on that
start. One uses `0111101010000` at site −878 over 13 consecutive ticks,
the other uses `1000011110110011101` at sites −890 through −872 in
a single row. The proof makes no claim about later hits after ringing.

## Two launches and two contacts

| Initial input | Tick 10,055 | Tick 20,135 | Outcome |
| --- | --- | --- | --- |
| 1 | `011001` | `001100` | First alarm at 21,481 |
| 0 | `010101` | `101101` | No alarm at any time |

The same four central bits `0110` occur in both second contacts. Their
flanks matter. On input 1, the first contact has `0110` at sites 8
through 11 and the second at 9 through 12. The separate source taps
at tick 170 are sites 222, 221, 219 and 216. The second output at
tick 2,878 uses 2,923, 2,916, 2,915 and 2,912.
[Source](../../../Rule30/ForwardLoomBraidBell110LatchSource.lean) proves both
generated words and matches the source orbit above the 22-bit spacer.
[Result](../../../Rule30/ForwardLoomBraidBell110LatchResult.lean) verifies the
contacts directly from the initial row.

The replay also flips each of the eight generated cells separately in
eight interventions. All eight runs enter sleep by the third contact.
The edits establish sensitivity in this example. They do not establish
a transparent or delay-independent channel for arbitrary packets.
Only the source positions above the spacer inherit Refrain's timing
directly. An unbounded source clock on this particular western
installation requires a further proof.

## A counterexample for Bobbin

Substitute the 21-cell header and prefix-free X/Y tape directly at
site 0. Both the empty input and `0010` give the six-bit word
`101101` on their first contact. [Bobbin](../../../Rule30/ForwardLoomBraidBell110LatchBobbin.lean)
proves both enter permanent sleep even though the empty tape drains
and the other survives. The experiment rules out this direct wiring.
The successful external queue reader uses different information.

## Replay

```sh
python -m research forward_loom_braid_bell110_latch 1 --check-data
python -m research forward_loom_braid_bell110_latch 0 --laps 4
python -m research forward_loom_braid_bell110_latch 1 --edit 4
python -m unittest discover -s tests -p 'test_forward_loom_braid_bell110_latch.py'
```

The replay uses the accelerated orbit and preload runners when available.
The data check compares both crossing words and the detector trace with
the constants used by Lean. Optional edits 0 to 3 affect the first
generated word, 4 to 7 the second. The default replay is autonomous.
