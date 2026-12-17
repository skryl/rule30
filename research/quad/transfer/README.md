# An updated command controls a write in the next record

A moving pulse can use one stored bit to change **another independent
bit**. It does this repeatedly on an unbounded stream. The command
and target occupy disjoint records. All subsequent records stay
prepared while the current pair is being processed.

The [earlier glider](../glider/README.md) carries an enable bit
q = a AND b computed by a trigger. Here each command p produces
w = p XOR q. A literal copy of that value near the end of the
command record controls a NAND decision. The decision crosses
the seam and selects the update of the adjacent target d.

```text
new target = d XOR (q AND w)
           = d XOR (q AND NOT p)
```

When enabled, command 0 complements its target and command 1
leaves its value unchanged. When disabled, every target returns
its original value. A local NOR immediately reads the write.

## Replay

```sh
make orbit_fast
python3 -m research quad_transfer 010100111001
python3 -m research quad_transfer 010100111001 --inputs 10
python3 -m research quad_transfer --check
```

Each triple pdu supplies three independent bits. The first operation
uses command p and target d. The second uses command u and a separate
target initialized to NOT d. Pairing complementary target spellings
keeps every block the same size. The two writes can take any of the
four possible pairs of values.

| Block | pdu | Enabled writes | Disabled writes | Second write tick | Physical site |
| ---: | --- | --- | --- | ---: | ---: |
| 0 | 010 | 01 | 10 | 970 | −38 |
| 1 | 100 | 00 | 01 | 1,750 | −304 |
| 2 | 111 | 10 | 10 | 2,500 | −548 |
| 3 | 001 | 11 | 01 | 3,280 | −814 |

The [encoder](quad_transfer.py) starts the first command at tick
391. Blocks arrive every 765 ticks. Within a block the original
target d sets the width and duration of the first operation. If d
is 0, the second command begins 390 ticks later and 133 physical
sites left. If d is 1, it begins 375 ticks later and 122 sites left.

## Physical data flow

In the frame moving one site right per tick, let j be the upper
boundary of a command. Its 255 rays occupy j−255 through j−1.
The target ends at j−256. The two uppermost data rays j−1 and
j−256 initially hold NOT p and NOT d. Both records' entire
prepared spellings depend only on their own bit and phase.
The complete target follows its ordinary periodic sequence through
relative tick 197 for either value of p and either launch mode.

| Relative tick | Frame site | Value |
| ---: | --- | --- |
| 1 | j−1 | w = p XOR q |
| 2 | j−3 | w |
| 199 | j−248 | w |
| 200 | j−250 | NOT w |
| 201 | j−252 | v = NOT (q AND NOT w) = NAND(p,q) |
| 203 | j−254 | v |
| 204 | j−256 | y = d XOR (q AND w) |
| 205 | j−258 | NOR(d,y) |

At tick 203 the sites j−256, j−255, j−254 hold NOT (d XOR q),
0 and v. The next Rule 30 update writes y directly at j−256.
At tick 204 the sites j−258 and j−257 hold 1 and d, giving the
NOR one tick later.

The [causal tests](../../../tests/python/quad/test_quad_transfer.py) use separate
diagnostic runs. Replacing only the flag at tick 199 by z makes
the write d XOR (q AND z). Replacing only the NAND at tick 201
by a chosen value selects opposite writes for either launch
mode. Replacing the write at 204 by e gives NOR(d,e). Lean
proves all three intervention formulas. The ordinary scan runs
without any replacements. Equality of the flag values at ticks
1 and 199 does not establish a single wire between those sites.

For the first operation of block i the write appears at tick
595 + 765i and physical site 84 − 255i. With inputs 11, the next
reading at tick 596 + 765i and site 83 − 255i is 1 exactly when
p = 1 and d = 0. This is an exact test of a local pair on that
sampling schedule.

## Proof and limits

The [command](../../../Rule30/Quad/GliderStage.lean) uses temporal paths
DA or AD, and the target uses DDA or A. D is the 13-ray path and
A the 242-ray path from the [period-23 bank](../hidden/README.md).
A 255-ray prefix converts the trigger signal to a 23-ray marker.
All four command and target choices regenerate that marker even
with completely arbitrary material above it.

The Lean kernel checks the [crossings](../../../Rule30/Quad/GliderPath.lean),
the [target's isolation](../../../Rule30/Quad/GliderSeam.lean) and the
[local gates](../../../Rule30/Quad/GliderLogic.lean). The
[whole-stream proof](../../../Rule30/Quad/GliderProgram.lean) uses induction
on the block index. It covers every input stream and every tick
of the waiting suffix. A finite string of triples followed by 000
blocks needs fixed left and right backgrounds of periods 46,920
and 372. Additional records to the right of the trigger remain
independent. Every fixed finite prefix eventually returns, with
a period bound depending on its size.

The pulse carries a computed choice from command to target. It
regenerates the original enable q after that operation. The next
command is prepared in advance. The construction still lacks a way
to feed a modified target back as a new command or revisit a growing
collection of modified records with their updated meanings intact.
Turing universality remains open.
