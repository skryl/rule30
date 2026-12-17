# Growing serial words and the Grid alarm

The [Relay](../strike_grid_relay/README.md) has a bounded
register, but it also transforms an entire eastern word that grows
at every turn. There is a direct Lean simulation of this full-word
source, including its stationary physical halt detector. Separately,
three serial sources can run the fixed universal eight-appendant
table. Two even match the Grid's starting words and exact growth rate.
Their first literal append operation fails on **every** Grid table.
The mismatch below concerns word layouts. Universality of the 81
physical word transformations remains open.

For an actual universal moving reader on a board with an active
stationary receiver, see [Cadence](../strike_grid_cadence/README.md).

## What runs on the Rule 30 orbit

A [serial machine](../../../Rule30/PentaTollEastStrikeGridFifoSerial.lean)
consumes an entire finite binary word from left to right. A state
transition may emit a fixed finite word. A final transition emits
the last suffix. Each new pass starts in the same control state.
Any information retained across passes must be on the word.
Memory bounds below count streaming state bits. They exclude the
finite transition tables, constant outputs and the growing data.

For a fixed west word L of length B, [Window.pass](../../../Rule30/PentaTollEastStrikeGridFifoSerialWindow.lean)
has a simple description. Join L, the current word and 2B zeros.
Apply B rounds of the overlapping triple map

    a b c  ↦  a XOR (b OR c)

without wrap or padding between rounds. The resulting word is B cells
longer. This is also a single streaming pass using 1 + 4B control bits.
The [Grid source](../../../Rule30/PentaTollEastStrikeGridFifoSerialGrid.lean)
composes three such passes with B = 524,288, using the arm, collect
and gate commands of one fixed Relay table. Each of the four entries
of the table can store zero, store one or stop.

At startup, the first input bit selects the eight-site packet, with
zero used for an empty input. The remaining input bits are copied
literally and followed by one high. From there to the right the row
is blank. The whole west is shared across inputs. The new high endpoint
of the current word travels right at full speed. The previously proved
western return supplies all three constants on every pass. Thus after k
turns the exact word length is

    9 + length(input without its head) + 1,572,864 k.

This is growth within a single run. It need not represent additional
useful queue storage. No advance simulation or subsequent data injection
is used. The three passes use 6,291,459 state bits in the explicit serial
construction.

[Grid.simulation](../../../Rule30/PentaTollEastStrikeGridFifoSerialSimulation.lean)
advances one turn in 1,572,864 ticks. The halt predicate is a low bit
at word index 5. On the same orbit, the fixed 118,695-site Plate fires
exactly at ticks

    524,288 s + 69,537

for which the word at turn floor(s/3) is halted. Once halted, every
subsequent slot reports. There are no intermediate false reports.
One fixed table demonstrates both outcomes. Changing only initial site
7 switches from perpetual growth with no alarm to a halt on the first
turn with recurrent reports. This specific test depends only on the
initial head. The perpetual reports also put the halted rows outside
the [finite western schedule cutoff](../../../Rule30/PentaTollEastStrikeGridFifoDeadline.lean).

## Universal serial compilers

All three use the original [Track.Fixed](../../../Rule30/DoubleRelayBobbinTrackFixed.lean)
source, whose queue eventually empties exactly on a simulated halt.

| Source | Streaming bits | One turn | Physical status |
|---|---:|---|---|
| [Tag](../../../Rule30/PentaTollEastStrikeGridFifoSerialFixed.lean) | 29 | Eight tag commands | Abstract transducer |
| [Framed](../../../Rule30/PentaTollEastStrikeGridFifoSerialUniversal.lean) | ≤139 | One conditional push or one pop | Starting word and lengths match |
| [Masked](../../../Rule30/PentaTollEastStrikeGridFifoSerialMasked.lean) | ≤269 | Same, conjugated by an involution | Starting word, lengths and a large unchanged strip match |

Tag strips six presence bits, runs a complete revolution and restores
the bits if any queue remains. The large fixed appendants are constant
outputs. A short streaming-state description gives no comparable bound
on the total circuit size.

The framed table expands each rule into a conditional push per output
bit, followed by one unconditional pop. The old head controls every
push. Its packet is followed by a 56-bit little-endian stage counter,
then pairs 1b for each live bit b, a low delimiter and a history ending
in a high. Every pass prefixes the history with the old presence and
head bits and enough zeros to reach the fixed total growth. The inverse
of a step on valid words is unique by [Frame.Table.injective](../../../Rule30/PentaTollEastStrikeGridFifoSerialRecover.lean).
The source needs no schedule from the outside.

The mask leaves the first 64 cells alone. In each following 16-cell
block, or final fragment with at least four cells, it flips bit 1, keeps
bit 3 and XORs all other bits with bit 3. A two-cell fragment has its
first bit flipped. Other short fragments are unchanged. The transformation
is an involution and preserves the status bit. On whole Weave letters
the two blocks become opposite alternating patterns. The mask can be
installed with the Grid's high endpoint on every Fixed input.

## What blocks physical compilation

1. The original zero letter produces the little-endian periodic word
   0x5557. At tick 30 it is 0xc7dc, and at tick 406 it is a one-site
   rotation of that pattern. At tick 376 it is 0x411d, different from
   the corresponding rotation of the initial word. Thus a return to
   the initial pattern would contradict the later rotating orbit.
   [Ring.never](../../../Rule30/PentaTollEastStrikeGridFifoSerialRing.lean) and
   [Front.delay](../../../Rule30/PentaTollEastStrikeGridFifoSerialBarrier.lean)
   rule out the first in-place push through tick 301,989,864.
2. The mask repairs this interior. [Mask.bulk](../../../Rule30/PentaTollEastStrikeGridFifoSerialProtected.lean)
   proves that 602,406,880 consecutive cells really are unchanged at
   tick 1,572,864 for every compiled input and every Relay table.
3. The boundary still rules out the update. [Edge.fullSpeed](../../../Rule30/PentaTollEastStrikeGridFifoSerialForced.lean)
   applies to **any two distinct equal-width local codewords** for the
   binary letters before Weave expansion. Every Fixed word has a last
   high followed by at least 37,748,734 zeros. Comparing with a shift by
   one block gives a rightmost disagreement that must travel right one
   cell per tick. For block width L and 2t ≤ 37,748,733 L, any unchanged
   copy of all the old data displaced by at most t must move exactly
   t cells to the right. The exterior is arbitrary.
4. At that only remaining position the masked append needs an extra
   high beyond the moving endpoint. [Mask.nowhere](../../../Rule30/PentaTollEastStrikeGridFifoSerialMaskLimit.lean)
   excludes every displacement of the full first output within speed
   one through tick 301,989,864. Even if the delimiter and history are
   discarded, the new pair alone is inconsistent at even ticks, including
   the Grid step. This leaves encodings that change the retained data
   or use other moving representations open.

## Replay

Run `python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_serial`.
The [small replay](penta_toll_east_strike_grid_serial.py) compares
finite passes with independent light cones, follows the rotating ring,
checks the mask on truncated blocks, and checks tiny programs through
full revolutions. Most tests shorten the history padding to eight cells.
One also checks the exact 1,572,864-cell stride. The general bounds and
simulation are Lean theorems. Import
`Rule30.PentaTollEastStrikeGridFifoSerialMaskLimit` for this chain.
