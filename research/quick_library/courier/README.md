# A computed bit chooses a record at arbitrary distance

A ten-cell launch sends a command west. At every sufficiently distant
pair of records the command **selects one record, toggles it, reads
the new value into a third cell and restores both originals**. A
single change to a computed bit at tick 32 reverses the choice. The
three inputs at the receiving end are identical in the comparison.

One initial row already gives infinitely many such operations. At
every sufficiently deep [register address](../seal/README.md)
they recur with the upper record changing between visits. All three
data bits return in four visits. A fixed observer also recognizes
the command after an arbitrarily long trip.

[Launch](../../../Rule30/QuickLibraryCourierLaunch.lean) ·
[Choice and read](../../../Rule30/QuickLibraryCourierWrite.lean) ·
[Repeated operations](../../../Rule30/QuickLibraryCourierMemory.lean) ·
[Fixed observer](../../../Rule30/QuickLibraryCourierWatch.lean) ·
[Replay](quick_library_courier.py)

## A pair of writes on the same trajectory

Repeat **100000011** from positions divisible by nine. Beginning at
site j = 5 write the low ten bits of

    0x203 + 4 I + 8 J + 256 K

in order of increasing site. The literal inputs I, J, K are at sites
7, 8, 13. At tick t, ray r means physical site r + t. A receiver reads
three adjacent rays A, C, D in descending order from r.

For inputs 101 the first two receivers below see these triples.

| Operation | Ray −1,466 | Ray −1,492 |
| --- | --- | --- |
| Load | tick 904 · 000 | tick 920 · 000 |
| Write | tick 975 · 100 | tick 991 · 011 |
| Read | tick 981 · 000 | tick 997 · 111 |
| Restore | tick 1,064 · 001 | tick 1,080 · 001 |

The first toggles A and the second toggles C. In this example D at
the read equals its value at the write XOR the selected new bit XOR
one. The restore promise covers A and C. Flipping the computed bit
at physical site −1 at tick 32 makes the first receiver choose C.
Changing K at time zero has the same effect on the choice.

## The two sites that carry the command

At tick 32 a cell holds K XOR NOT (I OR J). Its moving ray is
j − 52 + 14 when I OR J is high, j − 52 + 17 otherwise. At tick
40 the new command is Q = NOR(I,J), B = K. Number this hop zero.

At hop k the clock is T = 40 + 8k and the edge ray is
E = j − 65 − 13k. Rays E+2 and E+3 both hold Q. The payload B is
a literal bit at **E+14 when Q is high, E+17 otherwise**. Each hop
has the following effect.

    Q' = NOT Q
    B' = B XOR NOT Q

The selected cell moves eight physical sites west on one transfer
and two on the other. Reversing just the selected bit at any hop
reverses every subsequent selected bit. The [short invariant](../../../Rule30/QuickLibraryCourier.lean)
needs 16 or 18 cells, the undisturbed background to the west and
no conditions farther east.

## Addressing, reading and restoring

For r ≤ j − 1,469 divide j − 65 − r by 13. The quotient is k
and the remainder is d. The relevant hop has E = r+d. A
[table of 26 entries](../../../Rule30/QuickLibraryCourierScript.lean) indexed
by Q and d gives four offsets from T and two fixed bits h and s.
The table uses no information from B or the receiving data.

Put U = B XOR h. Subscripts 0, 1, 2, 3 denote load, write, read,
restore. These are simultaneous raw cell equalities.

    A₁ = A₀ XOR U
    C₁ = C₀ XOR NOT U
    D₂ = D₁ XOR (if U then A₁ else C₁) XOR s
    A₃ = A₀
    C₃ = C₀

One may prescribe A₀, C₀, D₀ by encoding three initial sites on the
receiver. The rest of the lower row is arbitrary. Even starting
instead with arbitrary data at the write, the read still has this
form, and the restore toggles the same record again. A separate
one-cell comparison at the write reverses D₂ precisely when the edit
is to the selected record.

The proof first follows the ten-cell launch through tick 904. The
[longer invariant](../../../Rule30/QuickLibraryCourierWide.lean) then covers
321 cells at every hop. This suffices for all four observations,
including the latest at offset 160. The kernel checks 13 residues,
four Q,B values and eight initial triples. The extended invariant
also holds for the specific edit at tick 32. The shorter invariant
alone makes no such claim about every possible edit in flight.

## How often the operation occurs

Each r in the stated range and r−26 execute the same four offsets,
16 ticks apart, with opposite selections. The
[sweep theorem](../../../Rule30/QuickLibraryCourierBand.lean) gives both
operations again and again on the original row. A sufficient common
interval is 72 × 2^(j+35−r). Earlier returns often suffice.

For a sharper clock let P = 72 × 2ⁿ. Compare the moving rows at
ticks zero and P. Let r be the rightmost difference. These r decrease
strictly with n. For every n ≥ 1,478 the operation above repeats
with interval P at this r. In contrast to the longer interval, this
one **inverts A on every visit**, before and after the write. A fixed
affine map gives the next triple from the present one at each phase.
Four visits restore the entire triple. Every higher ray returns
each visit. Replacing the lower data by the encoding of any initial
triple preserves this schedule at the specified receiver.

The [first effective command](../../../Rule30/QuickLibraryCourierGate.lean)
also has a simpler description. Its time is at offset 8 through 17,
between load and write. Put V equal to B with a phase-dependent sign.

| Condition | Next A | Next C |
| --- | --- | --- |
| Q differs from parity of d | A XOR V | C XOR A |
| Q equals parity of d | NOT A | C XOR (A OR V) |

In the second case the changing A alternately admits and blocks V.
A comparison reversing the payload alone at **any earlier hop**
preserves every ray at or below the receiver up to the issue tick.
At the next tick it reverses A in the first case, C exactly when
the gate is open in the second case. The [reuse proof](../../../Rule30/QuickLibraryCourierReuse.lean)
identifies a later switch address with this A output. On open visits
it also identifies the C output, up to a fixed sign, in a later
selected write and reload. The two identifications can use different
offsets.

## Fixed observation sites

Instead start at j = 86 + 180m, for any m ≥ 0. Wait for the **first**
disagreement between sites 0 and −9. The next tick gives Q at site 3
and K at site 15 if Q is high, site 18 otherwise. Eight more ticks
later the next written bit appears at site 13 if Q was high, site 10
otherwise. It equals K XOR (I OR J). The first disagreement occurs
at 135 + 288m. The observer never uses m or a timeout and never
rearms after this test.

## Checks and limits

    lake build Rule30.QuickLibraryCourierBand
    make orbit_fast
    python3 -m research quick_library_courier 101 --diagnostic
    python3 -m research quick_library_courier 101 --hop 110 --diagnostic
    python3 -m research quick_library_courier 101 --watch 3
    python3 -m research quick_library_courier --check
    python3 -m unittest discover -s tests -p 'test_quick_library_courier.py'

The replay samples physical cells, including all 416 combinations
at the addressed receiver. The numerical examples use accessible
times. The unbounded repetitions use the Lean proofs. All edits
belong to separate causal comparisons. No computation on the
ordinary trajectory uses those edits or the timing tables as inputs.

The travelling command itself has only four states. At a given deep
receiver its Q and B recur at the same phase, even when its data
change. The construction has yet to let an arbitrary sequence of
newly read memory values determine future travelling commands.
The fixed observer recognizes this particular finite calculation.
Unrestricted computation and halting remain open.
