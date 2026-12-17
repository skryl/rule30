# Gear repeats two-input gates on Bobbin

The original five appendants `10000, 00100, 01000, 0, 00110` support
an arbitrary finite array of independent pairs. After one sweep the
entire queue and command phase return every four sweeps. Each pass
generates all sixteen Boolean truth tables at fixed command positions.
The same tape works for any number of passes.

This is a cyclic tag source construction. Positions below are ordinary
single-bit pop counts, starting at zero. A reader using the positions
is external. No physical Rule 30 alarm follows here. The generated
gates have a feedback path to the stored data, demonstrated by a
one-bit edit. The unedited array repeats its data exactly. A controller
that autonomously changes them to execute further instructions remains
open.

## Reading and writing

For `n` pairs the input has `15365 n + 7659` bits. At pair `j`,
add `15365 j` to offsets 5147 and 15362 to install B and its
complement. The rest of this pair depends only on A. No gate value
enters the encoder. [Gear.pairs](../../../Rule30/ForwardLoomBobbinGearRead.lean)
proves this separation on the binary word.

For pass `k ≥ 0` and pair `j`, read the queue head at

```text
15365 n + 7659 + (61440 n + 30630) k + 15360 j + site
```

[Gear.repeated](../../../Rule30/ForwardLoomBobbinGearRead.lean) proves that
this head is the chosen truth table applied to that pair. The four
bits of the table are in order 00, 01, 10, 11.

| Table | Site | Table | Site | Table | Site | Table | Site |
|---|---:|---|---:|---|---:|---|---:|
| 0000 | 5147 | 0100 | 5158 | 1000 | 5148 | 1100 | 5141 |
| 0001 AND | 5162 | 0101 | 5209 | 1001 | 5182 | 1101 | 5248 |
| 0010 | 5164 | 0110 XOR | 5187 | 1010 | 5204 | 1110 NAND | 5268 |
| 0011 | 5144 | 0111 OR | 5146 | 1011 | 5156 | 1111 | 5153 |

The high B command appends `01000` at phase two. Its unique high
arrives at AND for A = 1 and OR for A = 0. [Gear.onStart and
Gear.again](../../../Rule30/ForwardLoomBobbinGearFeed.lean) follow this
very block through the FIFO. They identify the old suffix ahead
of it, the previously generated prefix and the head at the receiving
command. [Gear.home](../../../Rule30/ForwardLoomBobbinGearRun.lean) and
[Gear.recovered](../../../Rule30/ForwardLoomBobbinGearRead.lean) locate B at
every subsequent input pass.

## Permanent change from one generated bit

Choose any pair 11 and any pass. At that pair's AND command,
substitute a low for the high at the head. Leave every other
queue bit and the phase unchanged. All later commands use the
ordinary program.

[Gear.fault and Gear.loss](../../../Rule30/ForwardLoomBobbinGearEdit.lean)
prove that every such continuation returns with the chosen B low,
then delivers low AND and B forever. Every other cell is preserved.
The edited pair consumes five fewer commands per sweep once the
shorter word reaches the next generation. If the old period is T,
the next output page begins T − 15 commands after the current one.
Later pages are T − 20 apart. Cells after the edited pair move five
positions earlier within these pages.

The Lean witness starts the edited continuation at the same absolute
phase by prepending zeros to an edited copy of the current queue.
The two queues agree at the edited command except for their head.
The theorem quantifies over all continuations from this changed head.

## Four recurring words

[Gear.returns](../../../Rule30/ForwardLoomBobbinGearData.lean) checks four
words by kernel reduction of the exact residue FIFO. For row i
modulo four, the entering phases are `0,4,2,0`, the lengths are
`2610,2551,2512,2537`. Reading word i emits word i + 1 and ends
at the entering phase of row i − 1. Thus four consecutive words
in *descending* order return the phase and emit their successors.
A trailer of three such words advances the phase by one row.

A five-bit pulse also regenerates with zero phase change. The four
pulses are `00100,01000,10000,01000`. The A setting exchanges the
position of a run of 1029 pulses and a pair of long words before
the B slot. In the first row their lengths 5145 and 5147 align B
at the same command. Their emitted lengths 5145 and 5161 separate
the destinations by 16 commands. A zero-filled five-bit slot at
installation emits nothing and supplies the one-sweep alignment
correction. [Gear.frameStep](../../../Rule30/ForwardLoomBobbinGearFrame.lean)
proves closure for the complete frame. [Gear.runs and
Gear.live](../../../Rule30/ForwardLoomBobbinGearRun.lean) prove recurrence
and nonexhaustion with any number of frames.

## Replay

[The Python replay](forward_loom_bobbin_gear.py) uses one deque pop
per source command. On pairs 00, 01, 10, 11 the first output page
starts at 69119. With no edit the next is at 345509. Erasing AND
in the last pair on the first pass moves it to 345494. B becomes
0100 and the four AND results become 0000.

```sh
python3 -m research forward_loom_bobbin_gear 00011011
python3 -m research forward_loom_bobbin_gear 00011011 --erase 0 3
python3 -m unittest test_forward_loom_bobbin_gear
```
