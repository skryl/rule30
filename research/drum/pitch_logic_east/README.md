# Two eastern cells drive a programmable receipt

A single initial Rule 30 row now connects the [eastern lamp](../east_lamp/README.md)
to either [two-bit logic](../pitch_logic/README.md) or a [nine-way
card](../pitch_logic_nine/README.md). Only sites **+209** and **+219** depend on
the input pair (a,b). All four initializations share the western program.
The east from +698 onward is arbitrary.

The separate [two-receipt construction](../pitch_logic_intake/README.md)
delivers independent eastern inputs to two successive nine-way cards.

The original Pitch block k starts at tick 39k, with origin −18k.
Its pin is one cell west of the origin. Its lamp is sampled at that same
site eight ticks later.

| Event | Tick | Site | Value |
|---|---:|---:|---|
| First pin, block 90 | 3,510 | −1,621 | a |
| Eastern lamp, block 92 | 3,596 | −1,657 | a |
| First two-bit receipt, block 195 | 7,605 | −3,511 and −3,508 | a and b |
| First nine-way receipt, block 216 | 8,424 | −3,889 and −3,886 | a and b |

The last two rows use different continuations of the same transfer.
Both receive the operands directly from the evolving row. A separate
diagnostic flips only the block 92 lamp, after recording it. Then the
same west delivers (NOT a,b). The earlier pin, the rear operand and all
unread commands survive this intervention.

## How the clocks meet

After 225 priming commands, follow 316 turns of the eastern lamp
program. A fixed 19-command ending merges the eight ordinary and
diagnostic cases into four distinct 36-cell packets. At tick 7,280
the packet begins at −3,372. The choice of route is independent of both
operands and the diagnostic.

One 16-cell command, 19160, lasts nine ticks. This changes the phase
of the 13-tick commands while keeping all later western commands
independent of the data. Two ordinary turns then give a 20-cell packet.
The result lies on the original Pitch clock at block 188. Seven more
blocks put the data in the normal input format. The front pin and
both watched Pitch lamp columns remain low during these seven blocks.

[EastPath](../../../Rule30/DrumPitchLogicEastPath.lean) checks all eight
transfers. [EastAlign](../../../Rule30/DrumPitchLogicEastAlign.lean) checks
the nine-tick command and restoration. [East](../../../Rule30/DrumPitchLogicEast.lean)
proves the literal pin and lamp coordinates, arbitrary subsequent
commands in `dispatch`, the unmodified orbit in `receipt` and `global`,
the single-lamp test in `causal` and eventual periodicity of the
western stock in `periodic` for eventually periodic programs.

## Two-bit updates

Choose any number n ≥ 0 of quiet five-block waits. The first pair
appears on block 195+5n, followed by an arbitrary sequence of two-bit
updates spaced 20R blocks apart, with R ≥ 2. The status at local
site +4 already holds NAND(a,b) at the first receipt.

For R = 2 and n = 1, the first receipt is on block 200. Starting
from 11, writing NAND to the front lane and retaining the rear lane
gives 11 → 01 → 11. In the lamp diagnostic the same commands give
01 → 11 → 01.

## Nine-way cards

The [East.Nine](../../../Rule30/DrumPitchLogicEastNine.lean) continuation
uses three five-block waits, then 1+9s six-block groups, for any
s ≥ 0. Throughout those groups the front pins and both card taps stay
low. The first card starts at block 54(4+s). It emits all nine pairs of
data and report samples and rearms the next card with front zero and
rear b XOR (a AND toggle).

For a stop card with toggle on, digit zero, input 10 and s = 0, the
report is high at tick 8,549, site −3,943. The data samples are
000000100. The next card reads 01. Clearing the block 92 lamp suppresses
both highs and leaves 00 for the next card. The theorem `alarm`
compares the two report cells. Theorems `waiting` and `dormant`
cover all later cards on the unmodified row.

This construction admits one pair. Afterward the logic register can
compute indefinitely. The nine-way controller remains ready, with no
new high admissions. The growing return line of a general computation
still requires a separate mechanism.

## Replay

```sh
make orbit_fast
python -m research drum_pitch_logic_east --wait 1
python -m research drum_pitch_logic_east --wait 1 --flip
python -m research drum_pitch_logic_east_nine
python -m research drum_pitch_logic_east_nine --flip
python -m research drum_pitch_logic_east_nine --all
python -m unittest discover -s tests -p 'test_drum_pitch_logic_east*.py' -v
```

The replay samples a single light cone beginning at the two eastern
cells. It checks the western command windows, the original pin and lamp,
the 36-cell packet, quiet groups and later register packets. The
nine-way exhaustive option covers 36 cards, four input pairs and both
lamp branches, for 288 physical runs.
