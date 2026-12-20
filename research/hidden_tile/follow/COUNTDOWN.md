# A stationary countdown on a periodic Rule 30 background

Watch cells 0 through 9 at **every** tick, starting at zero. The first
`1110101010` is the event. The observer needs no arithmetic, length,
moving coordinates or clock. Only the initial row is supplied to Rule 30.

Two independently set switches A and B use five cells of the existing
[HiddenSpark](../spark/) gate. Two binary strings U and V of equal length n
supply the data. Let d count the positions where both data bits are high.

| Inputs | First event |
| --- | --- |
| A or B low | Never |
| Both high | Tick `514 + 2388 K`, where `K = 16 + 158 n − d` |

The data determine the **time** of the event. Only the two switches
determine whether it happens at all. This distinction matters for a
halting reduction. This construction alone does not make eventual firing
undecidable.

## Why the same station can wait arbitrarily long

Use ray j for cell j+t at tick t. After the source, a period-34 interface
presents a base pulse on ray 161 at tick 612 K, with exactly the required
idle behavior up to that point. To the west, a period-40,596 field of
read sections extends indefinitely. No signal or continued interaction
from an external computer is involved.

Two read sections occupy 2,388 cells and carry a base pulse through in
1,776 ticks. The difference of 612 is one unit of delay. After 2,388
ticks the **same physical station** therefore has the original type of
input with K reduced by one. The two-section shift restores the western
field in absolute coordinates. The argument works for every positive K.
For an absent pulse the same step restores the idle condition forever.

Three short checks suffice for the detector proof. A pulse due now hits
after 514 ticks. A pulse due after 612 ticks misses the entire beat.
When the pulse is two or more units away, the first 1,224 idle ticks
suffice to guarantee silence throughout the beat. Each case uses only a
finite strip, allowing an arbitrary unknown continuation on its eastern
side. Induction proves first occurrence in the active case and complete
absence in the idle case. Later matches after a first event are immaterial.

At ticks 514 + 2,388 i up to and including the first event, cell 0 alone
reads zero until i = K, then one. On a dormant board this cell reads zero
at every such sample. At the first match, cell 0 becomes the raw register
carried west forever. At intervals of 1,776 ticks it is 612 cells farther
west. A separate one-cell intervention at that match forces all later
register samples to the written value. This diagnostic establishes causal
use of the cell. The unmodified run carries a one.

## Loading the delay

A 1,193-cell bridge converts an active Spark into the first low pulse at
tick 1,033. If the Spark is dormant, the bridge remains idle indefinitely.
A fixed 13-instruction prefix brings the active pulse to the base state
at tick 9,792. Each pair (x,y) then occupies a 127,755-cell region.

* Repeat the six instructions `!x, x, y, !y, 0, 0` eighteen times.
  The x and y slots each occupy a fixed width and do not overlap.
* Append 22 zeros followed by `1, 0, 1, 0, 1, 0`. The 136 instructions
  preserve the phase and return to base.
* The duration is 158 × 612 ticks unless both operands are high, in
  which case the eighteen 34-tick savings shorten it by one full unit.

The installer never evaluates the products. For identical **absolute**
infinite backgrounds on every input, pad the data with up to 25 zero
pairs, making n a multiple of 26. This leaves d unchanged. The right-hand
period-26 pattern then starts in the same absolute phase for all boards.
Pass `align=True` to the Python installer for this convention.

## Evidence and replay

* [Strip checker](../../../Rule30/HiddenFollowCountdown.lean),
  [kernel certificates](../../../Rule30/HiddenFollowCountdownCheck.lean)
  and [stationary recurrence](../../../Rule30/HiddenFollowCountdownBeat.lean).
* [First occurrence and register continuation](../../../Rule30/HiddenFollowCountdownAlarm.lean).
* [Trigger bridge](../../../Rule30/HiddenFollowCountdownSpark.lean),
  [operand program](../../../Rule30/HiddenFollowCountdownProgram.lean),
  [complete board](../../../Rule30/HiddenFollowCountdownInput.lean) and
  [absolute backgrounds](../../../Rule30/HiddenFollowCountdownFixed.lean).

From the repository root, build `orbit_fast` and run

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_countdown 1 1
python -m research.hidden_tile.follow.hidden_tile_follow_countdown 0 1
python -m research.hidden_tile.follow.hidden_tile_follow_countdown 1 1 1 1
python -m research.hidden_tile.follow.hidden_tile_follow_countdown 1 1 0 1
python -m research.hidden_tile.follow.hidden_tile_follow_countdown 1 1 --flip
```

The first scan uses a length-only upper bound. The native replay gives
38,722 for the empty active input and no match for the dormant input in
that interval. For one pair it gives 413,638 and 416,026 ticks respectively.
The Lean proof covers all ticks and arbitrary finite data lengths.
