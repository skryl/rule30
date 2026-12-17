# Two written bits drive the next instruction

At tick 4k, read the two cells starting at ordinary site −3k. They
select a write on a fresh pair. Four ticks later those two written
cells become the command at the new location. The
[Lean machine](../../../Rule30/TransitStreamMachine.lean) accepts any finite
list of two-bit records between a fixed period-123 left background
and a blank right background. Every write preserves the complete
remaining list in its encoding. The program ends in an infinite stream
of records 11. Its last result decides whether the command settles
at 01 or alternates between 00 and 11.

The same local gate occurs on [arbitrarily deep pairs](#on-the-unbounded-register)
in the growing register of any nonempty finite seed on blank tails.
The program and deep-register theorems describe different uses of
the gate. Prescribing the commands on the deep register remains open.

## Instructions

List each pair from left to right, high bit first. Call the data B,C
and the old command U,V. The new command is the raw written pair

    B' = B XOR (C AND (U OR V))
    C' = C XOR U

| Old command | Operation on B,C |
| --- | --- |
| 00 | Keep both |
| 01 | Toggle B when C is high |
| 10 or 11 | Increment the two-bit number modulo four |

For example, run `01 11 01 11 01 11 01 00`. Starting in 00 leaves
the machine issuing 01 on the repeating tail. Each other initial pair
makes it alternate between 00 and 11. All inputs use the same program.

## The physical gate at any delay

For s ≥ 1 start the following segment at i, in increasing physical
order, with both exterior half-lines arbitrary.

    B C 1 (2s zeros) U V

At T = s+2 ticks read the pair at ordinary coordinates i+T and i+T+1.
For even T the table above is exact. For odd T complement B and C
before applying the table. [Lean proves](../../../Rule30/TransitStreamPair.lean)
the result simultaneously for every assignment. One tick before the
write the delimiter has become the NOR of U and V. This live value
participates in the update.

Every site strictly below i in the frame moving right has evolved
[exactly as with blank command cells](../../../Rule30/TransitStreamSuffix.lean).
At T = 2^(m+3) all m sites immediately below i return literally.
The four-tick stream uses an encoding to recover the next record at
a common short time.

In a second layout place a marker and a target at a−1 and a.
Leave a blank interval from a−2s−2 through a−2, and place a high
delimiter at a−2s−3. In the frame moving left, the target holds
the OR of the two old bits from tick one through tick s+1. At the
last of those ticks the marker flips for the first time. With a
blank incoming half-line it never flips. [One tick after the
arrival](../../../Rule30/TransitStreamRead.lean), the same output reads the
bit next to the delimiter, complemented for odd s. Its subsequent
values are [independent of both old bits forever](../../../Rule30/TransitStreamLatch.lean).
With the old target set high, three adjacent outputs include the
two controls and a [Toffoli result](../../../Rule30/TransitStreamWrite.lean).

## Encoding the stream

At the start of an instruction with command on p,p+1, read the tape
outwards from p−1 towards the left. The first seven bits are
`00001CB`. An [eight-bit inverse](../../../Rule30/TransitStreamCode.lean)
fills the rest so that after four ticks the incoming tape appears
verbatim, now starting one site before the new command. The bit at
the extreme left of each nine-cell input cone enters its output
by XOR. The inverse can therefore assign that bit uniquely once
the preceding eight and the desired output are known.

The fixed left background supplies the next record 11 and reproduces
itself. [A 22-bit segment](../../../Rule30/TransitStreamWall.lean) synchronizes
the inverse from all 256 possible states. Inserting a record changes
at most 123 additional initial cells, independently of the data
already loaded and of the starting command. [The invariant](../../../Rule30/TransitStreamRun.lean)
holds on the entire incoming half-row at every step. The command
cannot alter that remaining tape. This restriction leaves a general
feedback path into stored records unresolved.

## On the unbounded register

Start with any finite nonempty seed and blank tails. Let a be the
leftmost live cell. For delay 2ⁱ let D be the [rightmost change](../front/README.md)
in the frame moving right. At every odd multiple of that delay
the cell on D is high and the interval strictly between D and a
is blank whenever D < a. For D ≤ a−3 take s = floor((a−D−1)/2).
The command pair contains a, so its OR is high. The pair on D−2,D−1
now executes the gate. After s+2 further ticks the cell on D−2
is the XOR of its old value with the old value on D−1, independently
of the parity of s.

[This repeats](../../../Rule30/TransitStreamDeep.lean) at each of these
unboundedly many depths on one ordinary orbit. Any chosen visit
can instead receive prescribed inputs by changing just those two
addresses in the initial row. That alternative preparation leaves
all launches for the chosen gate intact. The theorem does not
guarantee every input pair on the unmodified orbit.

## Verification

    python3 -m research transit_stream
    python3 -m unittest discover -s tests -p test_transit_stream.py

[The tests](../../../tests/python/transit/test_transit_stream.py) check both parity cases,
the delayed latch, shielding of unread cells, inverse synchronization,
all three-record programs and continued operation. The native replay
compares the entire remaining encoded tape and the two command cells
with [the independent model](transit_stream.py). A second native
replay checks repeated writes at the deep addresses of the single-cell
seed. Neither replay edits cells in flight.
