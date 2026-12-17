# How fast can five rules copy the eight-rule queue?

A direct block simulation of the [fixed eight-rule program](../../../Rule30/DoubleRelayBobbinTrackFixed.lean)
by the [original five rules](../../forward_loom_bobbin/fifo/README.md) cannot
have a constant allowance of sweeps per source command. A second
proof rules out a constant allowance of individual pops, even when
a milestone falls inside a sweep.

The [simulation theorems](../../../Rule30/BobbinLogicSimulation.lean)
apply to **all ordinary Weave inputs**. Each such input uses only
the two eight-bit letters 10000000 and 01000000. This class contains
the two-counter compiler's inputs. The proofs do not show that the
hard examples occur among those more restricted inputs.

## Which simulation is excluded?

Run the five appendants 10000, 00100, 01000, 0, 00110. Record the
ordered list of high positions modulo five, together with the phase
of the next write. At each simulated source command boundary the
[layout](../../../Rule30/BobbinLogicLayout.lean) is

    fixed left word   code of the current eight-rule tape   fixed right word

Each source bit has its own fixed residue word in this layout. They
can have different lengths. Concatenating them in the orders 10 and
01 must give different words. There may be any finite set of layouts
including write phases. The simulation may switch between them at
each boundary and use any additional invariant. It may even select a
layout and duration by inspecting the whole input.

The initialization can be arbitrary. The theorem requires a
milestone for every ordinary Weave input and a matching next
milestone on every live step. The three excluded uniform allowances
are given in the namespace `Rule30.ForwardLoom.Bobbin.Fifo.Block`.

| Theorem | Five-rule cost per eight-rule command |
|---|---|
| `noSweeps` | Whole sweeps, each consuming the tape present when it starts |
| `noPops` | Individual high pops, with arbitrary intervening zeros |
| `noCommands` | Raw binary commands, including cuts inside a sweep |

These are restrictions on the evolving queue itself. There is no
external simulator or halting detector. The results leave open
variable costs, other encodings, simulation of a restricted input
class and other routes to universality.

## How the sweep count grows

For any n and h consider the eight-rule queue after **8n source
commands**, on input tapes all of length **24n·5^h bits**. Let C
count allowed pairs of initial and final layouts. Suppose every
such input reaches its exact final residue word in some number
of five-rule sweeps between zero and h.

| Initial source tapes covered | Necessary bound |
|---|---|
| Every ordinary Weave input of that length | C(h+1) ≥ 2^n |
| Every binary tape of that length | C(h+1) ≥ 4^n |

[Block.fixed](../../../Rule30/BobbinLogicResult.lean) proves these
inequalities. Even the initial and final layouts may depend on n,
h and hence the common input length. Only the final layout has to
distinguish 10 and 01. No upper bound on the size of either controller
is used. Since the length grows with h, the exponential lower bound is
in the number of simulated commands at these lengths. It is not an
exponential bound in the initial tape length.

The more precise `options` theorem counts allowed triples of initial
layout, final layout and sweep number. For one prescribed sweep date,
the bound of 2^n pairs is exact. [Menu.sharp](../../../Rule30/BobbinLogicSharp.lean)
uses that many pairs, each at **one positive sweep**. At write position
zero the five rules send residues 0 and 2 to 0 and 1. For each possible
prefix put its expected reply in this initial code on the right. In
the final layout keep the original prefix as a fixed left word. The
untouched middle is the surviving data. This upper bound explicitly
preloads each possible answer. It provides a check on the count
without supplying an iterative simulation.

### Why two messages suffice

Each [source packet](../../../Rule30/BobbinLogicPackets.lean) of eight
commands uses exactly one of slots 0 and 1 to write one of two
distinct twelve-bit words. For arbitrary tapes also activate one of
slots 2 and 3, independently producing one of two eight-bit words.
All replies in each family have the same number of zeros and ones.

Write N for the number of possible n-packet messages, either 2^n
or 4^n. Choose an n-packet message u and a 2n-packet message v
independently. Use the [test word](../../../Rule30/BobbinLogicTrial.lean)

    u repeated 5^h times   v repeated 5^h times

After 8n commands only the first u has been read. Its reply now
follows every copy of v. But the [phase action](../../../Rule30/ForwardLoomBobbinAction.lean)
of 5^h copies of any residue word is the identity on every list
of at most h entering phases. [Block.separate](../../../Rule30/BobbinLogicSplit.lean)
shows that for a given option the actual output therefore splits
as F(u) followed by G(v). Neither part uses the other message.

If G(v) covers the whole reply and final right flank, this fixes u
for the given v. If G(v) is shorter, F(u) must contain the entire
encoding of the surviving v copies. That fixes v for this option
and u. With fewer than N options there are fewer than N² pairs
of option and u. Among the N² second messages choose one outside
all these latter forced cases. Each option can now serve at most
one u. [Block.capacity](../../../Rule30/BobbinLogicCapacity.lean)
formalizes the count.

## Why an arbitrary command cut also costs time

Use a [reachable phase-four tape](../../../Rule30/BobbinLogicBurst.lean)
with n true letters, m+1 false letters and one final true letter.
Insert a zero after every logical bit except the last before
encoding the phase-zero input. Two source sweeps then give the
stated tape and phase. Reading the first n letters fires rule 5
once per letter. Its long appendant has one high and seven lows
for every bit of the payload, plus four more zeros. The proof
needs only four payload bits. The fixed table has at least 2^51.

Take n strictly larger than the total length of the two initial
flanks. A [shift of k high pops](../../../Rule30/BobbinLogicShift.lean)
retains the old queue beyond the first k residues and changes its
length by at most k. Let x be the encoded length of a Weave letter
in the initial layout, L and R its flank lengths, and let L' and D'
be the final left flank length and the entire final length after
the run of false letters. The [marker bound](../../../Rule30/BobbinLogicMarker.lean)
is

    m < k + L + n·x + x + R + L' + D'

If this failed, comparison of the two total lengths would force
both layouts to have the same length per Weave letter. The last
false letter and the final true marker cannot both move inside
the new run of false letters. Two adjacent blocks of one period
there are identical even if the cut is shifted. This limits k to
less than L + n·x + x − L'. The resulting possible growth is too
small to account for the long writes.

For a finite set of layouts, choose n once and take the largest
additive overhead across pairs. Increasing m now forces increasing
work for the same 8n commands. This argument uses an intermediate
milestone reached by the source, so the preparation of a phase-zero
input is fully unrestricted.

## Replay

```sh
lake build Rule30.BobbinLogicSimulation Rule30.BobbinLogicSharp
python -m research.bobbin.logic_blocks.bobbin_logic_blocks
python -m unittest tests.python.bobbin.test_bobbin_logic_blocks
```

The [replay](bobbin_logic_blocks.py) executes literal binary queues.
It uses the short sample payload 0101 for the long-write comparison.
With one long write, empty flanks, one residue per bit and m = 125,
the eight-rule tape grows from 1,024 to 1,052 bits. The marker bound
requires at least 66 five-rule high pops. The replay does not assume
that a matching endpoint exists.
