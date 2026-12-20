# Counting simultaneous ones on a period-34 field

Two binary words enter as independent slots on one initial row.
Rule 30 then runs without intervention. For words of length n, the
first break of a clock at the far end occurs at tick

```
T = 4342 n − 34 k
```

where k counts positions containing a one in both words. For example,
0110 and 1101 have one such position. Their clock breaks at tick 17,334.
The [proof for any length](../../../Rule30/HiddenFollowPhaseProduct.lean)
also identifies the 20 cells of the arriving pulse, so a western receiver
can use that pulse directly.

## Reading the field

Ray j means physical site j + t at tick t. In these coordinates
a bit u updates to u XOR (v OR w), where v and w are the next two
bits to the east. Only the pair (u, u OR v) at the edge of a region
can affect its western neighbor. The clock is a period-34 sequence
of these pairs. A break is the first disagreement with this sequence.

The pulse progresses westward in ray coordinates. While it traverses
one command, every later command stays on its own clock. Each command's
western clock leads its eastern one by 13 ticks. The pulse can arrive
in three states. The [state words](../../../Rule30/HiddenFollowPhase.lean)
are 38 bits at phase 4 for base, 20 at phase 18 for low, and 49 at phase
30 for high.

| Entering state | Command 0, 837 cells | Command 1, 1194 cells |
| --- | --- | --- |
| Base | Low after 647 ticks | High after 897 ticks |
| Low | Low after 633 ticks | High after 883 ticks |
| High | Base after 641 ticks | Base after 879 ticks |

Subtract the change of phase from each time in the table. A zero
then costs 633 ticks and a one costs 871. Entering high adds 34
ticks and suppresses the usual effect of the next command.

## Encoding

For a pair of bits A and B the commands in reading order are

```
[ NOT A, A ]   [ B, NOT B ]   [ 0, 0 ]
   2031 cells     2031 cells   1674 cells
```

Each bit chooses the order of two commands in its own slot.
[Fixed cells](../../../Rule30/HiddenFollowPhaseSlots.lean)
360 places west of each slot's eastern boundary identify the
bits up to a known inversion depending only on slot position.
[Loading](../../../Rule30/HiddenFollowPhaseInput.lean) changes
just 5736 n cells and a 20-cell low pulse. The remaining cells
on either side are arbitrary, so both backgrounds can be zero.

There are always two one commands. Only A = B = 1 puts them
side by side. Then the first makes a high pulse, the second
returns it to base, and the pair pays one 34-tick surcharge.
All other inputs pay twice. The final zeros restore low, so
successive records accumulate their time differences exactly.

With the first pulse at ray j, the terminal clock is at ray
j − 5736 n with initial phase 18 + 78 n modulo 34.
The [composition proof](../../../Rule30/HiddenFollowPhaseTravel.lean)
uses six [finite certificates](../../../Rule30/HiddenFollowPhaseCheck.lean)
covering any cells east of each incoming state. Every later
command stays valid regardless of earlier input values.

## Scope and replay

The controller has three states. The total elapsed time stores
an unbounded count as input length grows. Computing k numerically
from T still uses an external observer. A finite input supplies
only finitely many commands and both outcomes of each comparison
eventually reach the terminal ray. This alone gives neither
a halt alarm nor an indefinitely reusable program.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_phase 0110 1101 --states
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_phase.py'
```

The replay checks each predicted arrival against the actual row.
It also scans the terminal clock from tick zero without using the
dot product to select a sampling time. With the native runner built,
it uses the accelerated orbit sampler. The module's `--certificates`
option regenerates the Lean certificate table.

The [bridge](BRIDGE.md) connects a generated period-17 signal to the
first state of this field and consumes it against another stored bit.
