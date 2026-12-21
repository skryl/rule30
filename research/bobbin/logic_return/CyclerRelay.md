# One reusable instruction around a live register

Choose a single bit b, an input bit list, a number k of passes and a
ten-bit answer table. The input register starts at the number n of ones
in the list. The same six-sweep pulse runs k times on the same five-rule
Bobbin orbit.

| b | Instruction | After j passes |
|---:|---|---:|
| 0 | Hold | n |
| 1 | Increment | n + j |

The instruction writes itself again on every pass. Its size does not
grow with k. A separate timing word still supplies k pulses, followed by
one read. After 6k + 10 sweeps the **third binary cell from the end**
is the table entry at the instruction bit and the resulting count
modulo five. A second construction lets the **updated register select and write
the next instruction** for a different live register under a two-residue
promise. Both results concern the cyclic-tag source. Unlimited timing,
a self-replenishing selector and a direct Rule 30 implementation
remain open.

## One input, two outcomes

Take input `101`, hence n=2. Run three passes. The default flags
`1000010000` ask whether the result is zero modulo five. The first five
flags are for hold, the rest for increment.

| Instruction | Initial bits | Register checkpoints | Sweeps | Commands consumed | Output |
|---|---:|---|---:|---:|---:|
| Hold | 98,190 | 2 → 2 → 2 → 2 | 28 | 3,130,848 | 0 |
| Increment | 98,190 | 2 → 3 → 4 → 5 | 28 | 3,166,896 | 1 |

The [replay](bobbin_logic_return_cycler_relay.py) advances each binary
appendant directly. Every checkpoint compares the actual queue with the
formula. Nothing read from those checkpoints influences later commands.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_relay 0 101 3
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_relay 1 101 3
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_relay
lake build Rule30.BobbinLogicReturnCyclerRelaySlots
```

## Regeneration and common timing

Use the ordered residues of the highs modulo five. Thus 0ⁿ below denotes
n **highs** at residue zero. A phase history gives the entering write
cursor at the start of each sweep. A block's exit history is the phase
history seen by the next block. There are three fixed controller words,
L with 151 highs, R with 174 and I with 11.

| Entering phases | Word | Exit phases | Descendants after six sweeps |
|---|---|---|---|
| 002030 | 0ⁿ I | 412332 | 0ⁿ I |
| 002030 | L | 024024 | L 0 |
| 024024 | 0ⁿ | 024024 | 0ⁿ |
| 024024 | R | 412332 | R |

Thus L 0ⁿ R becomes L 0ⁿ⁺¹ R with precisely the same external phases
as the inactive word. The [regeneration proof](../../../Rule30/BobbinLogicReturnCyclerRelay.lean)
composes these finite checks for all k and n. Each generation preserves
high positions modulo five. Individual gaps between highs can change.

The [search](bobbin_logic_return_cycler_relay_search.py) constructs a
graph of [returning pieces](Anchor.md) and tests one extra residual 0
on the right of one piece. The pending 0 has to preserve all the
phases at that cut. Joining returns before and after this writer, then
finding an alternative path between the **same** endpoints, gave both
instructions. This is a witness search over a bounded family.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_relay_search --cap 150
```

The line beginning `002030 412332` gives L, R and I in that order.

## Reading both the instruction and the result

Changing the last entering phase from 0 to 3 [releases the register](../../../Rule30/BobbinLogicReturnCyclerRelayDrop.lean).
All stored highs become 3s. Each advances the next write cursor by one.
The two surviving control words leave different signatures while
agreeing on the net first shift. At phase 4 the first two outgoing
cursors (a,q) uniquely identify all ten cases.

| Count mod 5 | a | q on hold | q on increment |
|---:|---:|---:|---:|
| 0 | 4 | 4 | 3 |
| 1 | 0 | 2 | 0 |
| 2 | 1 | 2 | 4 |
| 3 | 2 | 1 | 4 |
| 4 | 3 | 4 | 1 |

[Decoding](../../../Rule30/BobbinLogicReturnCyclerRelayRead.lean)
uses five consecutive 3s having no overall effect. This reduces the
unbounded counter to ten finite checks. The [raw-bit theorem](../../../Rule30/BobbinLogicReturnCyclerRelaySensor.lean)
uses [sensor packets](Sensor.md) to compensate the remaining phase and
produce the selected appendant.

## Fixed-width installation

The eleven symbols of I occur in order inside R. Keeping those eleven
highs and enabling every other control high with b gives both layouts
at the same positions. Exactly 314 sites depend on b, all as direct
copies. The independent input bits each appear once, at sites
755 + 5i, starting with i=0. All other sites are fixed for a given k,
table and number of input slots.

The [slot theorem](../../../Rule30/BobbinLogicReturnCyclerRelaySlots.lean)
gives the same answer for this layout as for the compact one. Empty
slots add ordinary low commands. The right-hand timing word depends
only on k and the answer table. Its length still limits the run.


## A computed instruction for the next register

Start an increment register at n. Keep an independent second register
of m highs in the same queue. After k increments the first register
selects the next instruction by its **updated** count.

| (n + k) mod 5 | Instruction written around m | After j more passes |
|---:|---|---:|
| 0 | Hold | m |
| 2 | Increment | m + j |

Other residues are outside this theorem. At sweep 6k + 41 the first
register has disappeared, the second register is still m and the
source itself has written the selected L and R or I in their correct
positions. The second instruction then regenerates on each of its j
passes. The shared answer table gives the third bit from the end at
sweep 6(k + j) + 51.

Use k = 2, j = 3 and m = 2. The following runs differ by two ordinary
input highs in the first register. The command totals count individual
cyclic-tag bits consumed since initialization.

| n | n + k | At sweep 53 | At sweep 81 | Final result | Zero flag |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 13,575,402,145 | 13,578,627,688 | 2 | 0 |
| 5 | 7 | 13,579,266,900 | 13,582,531,341 | 5 | 1 |

For these k and j and this flag table the literal queues contain
352,973,590 + 5(n + m) bits. The [replay](bobbin_logic_return_cycler_dispatch.py)
stores repeated subwords by reference and evaluates the five binary
rules on them. It checks the predicted branch only after the new
instruction has appeared. Nothing is inserted into a running queue.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_dispatch 2 3 3 2
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_dispatch 2 5 3 2
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_dispatch
lake build Rule30.BobbinLogicReturnCyclerRelayNext
```

### How the register writes the next instruction

After the release pulse the [old controller](../../../Rule30/BobbinLogicReturnCyclerRelayBranch.lean)
presents the four phases `4300` or `1430` to its right. There are
[ten packet words](../../../Rule30/BobbinLogicReturnCyclerRelayPackets.lean),
one for each branch and each possible symbol. A packet passes its four
phases on unchanged. It emits its symbol on the selected branch and
disappears on the other. Two fixed words around the second register
preserve every one of its highs under both phase histories. The next
31 sweeps clear the old controller and finish producing the selected
instruction.

This allows an arbitrary finite [array of live registers](../../../Rule30/BobbinLogicReturnCyclerRelayArray.lean)
with either of two programs written between adjacent registers. Each
operand appears once in the [initial layout](../../../Rule30/BobbinLogicReturnCyclerRelayDispatch.lean).
The particular [two-register proof](../../../Rule30/BobbinLogicReturnCyclerRelayNext.lean)
uses just one of these preserved registers. Both alternatives, their
packet words and their pass counts are supplied at initialization.
Repeating this branch without allocating another selection stage is
still open.

A [different continuation](CyclerHead.md) removes the second pass budget
entirely. It gives a permanent choice of register rates or a hold/increment
mode with a fixed command-head pattern that reports the choice.
