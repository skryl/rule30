# Two stored writes open a scan of growing memory

A Rule 30 circuit selects two records in succession, reads both new
values together and computes their NOR. The result is a literal
cell. **On one finite input this bit alternately closes and opens
access to a sequence of records at unbounded distances.** Reversing
that bit in one comparison run closes access forever.

Farther down the same orbit, a scan can reach another pair of
records. Each receiver also selects, writes and reloads. Two
receivers arbitrarily far apart can be programmed independently.
Their results determine how far two successive scans proceed.

The dates are governed by binary counting. The observer follows
a moving window, and a closed scan ends the specified comparison.
Every other cell continues evolving. No general memory interpreter
or universal halting detector follows from these results.

[Entrance](../../../Rule30/QuickLibraryRankStartGate.lean) ·
[Access](../../../Rule30/QuickLibraryRank.lean) ·
[Two receivers](../../../Rule30/QuickLibraryRankChain.lean) ·
[Replay](quick_library_rank.py)

## The entrance

Ray r denotes ordinary site r+t at tick t. Repeat **100000011**
with each block starting at a multiple of nine. Starting at site
5 insert the low ten bits of 0x30f, lowest bit first. Put C, D, D
on rays 3, 2, 1. The entrance works for every choice of the cells
at and below zero. For the unbounded run use the repeating pattern
there and set both inputs to zero.

The first input pair with a high output on this run is 11, starting
at tick 1,152. The dates below are relative to each round. The four
receiver rays A, C, D, E are 4, 3, 2, 1.

| Tick | Operation |
| ---: | --- |
| 78 | A is zero. Ray 3 holds input C. |
| 142 | Switch A and complement C. Call that write U. D keeps its loaded value. |
| 160 | E now equals E at 142 XOR U. |
| 654 | A is one. Ray 2 holds input D. |
| 718 | Switch A and complement D. Call that write V. C keeps its second loaded value. |
| 736 | U is back on ray 3. E equals E at 718 XOR V. |
| 740 | E takes another XOR, this time with U. |
| 758 | The four rays hold 1, U, V, 1. |
| 759 | E is NOR(U,V), the carry C AND D. |
| 760 | E is C XOR D, the sum bit. |
| 1,152 | Rays 3, 2, 1 hold U, V, V. The entire controller above them is restored. |

Each round therefore runs a half adder, and both input bits invert.
The two outputs are ordinary physical cells at sites 760 and 761
in round zero. Each subsequent round adds 1,152 to the dates and
the sites. The [return proof](../../../Rule30/QuickLibraryRankStartRun.lean)
covers every round. No instructions arrive from outside the row.

## What the carry controls

At the next launch the carry is high **exactly when every strictly
positive ray matches the original 00 program**. A low carry stops
the comparison at ray 3 or 2. With unequal initial bits all rounds
have low carry. With equal initial bits the carries alternate.

Start the comparison at each positive multiple of 1,152 ticks.
Test rays 4 down through −59 against the initial repeating pattern.
If all 64 agree, move to the following thirteen-cell observation,
where k starts at zero.

    Local tick T = 40 + 8k
    Edge ray R = −60 − 13k
    Compare R, R−1, ..., R−12 with bits 16 down to 4 of 0x10e07.

The edge moves five physical sites west every eight ticks. Stop at
the first difference, testing higher rays first. There is no limit
on k. The [scan proof](../../../Rule30/QuickLibraryRankScan.lean) uses the
travelling [Courier](../courier/README.md) profile. If two rows
have their rightmost difference on a given ray, the rightmost
difference stays on that ray under all later ticks. This allows
each moving observation to identify the original launch difference.

With the 00 program, write P(n) = 72 × 2ⁿ and let r(n) be the
rightmost difference between the initial row and the row at P(n),
using ray coordinates. These addresses decrease strictly at all
the deep levels used below. Each lies at or below 14−n.
Launch L, starting at tick 1,152 × L for positive L, stops at
r(4 + ν₂(L)), where ν₂ counts the factors of two in L.
The [entrance comparison](../../../Rule30/QuickLibraryRankStartProbe.lean)
and [rank clock](../../../Rule30/QuickLibraryRankClock.lean) prove the law.
The first eight stop rays are 3, −1, 3, −2, 3, −1, 3, −5.

Three separate comparisons start on an open round with inputs 11.
Each changes one cell after the indicated tick.

| Change | Consequence |
| --- | --- |
| U at tick 142 | Both joint inputs at 758 are one. The next scan stops at 3. |
| V at tick 718 | The joint inputs are 0 and 1. The next scan stops at 2 and all later scans alternate 3, 2. |
| Carry at tick 759 | Both writes stay zero. The next scan stops at 1 and all later scans alternate 3, 1. |

The [causal proof](../../../Rule30/QuickLibraryRankStartCause.lean) allows
any lower data at the start of that round. The ordinary computation
uses none of these interventions.

## Receivers along the scan

A sufficient bound is n ≥ 1,478. This is a conservative mathematical
bound, far beyond the duration of the numerical examples. Take
r = r(n) and number visits at multiples of P(n), including visit 0.
Every ray strictly above r then matches the initial program. Ray r
inverts between visits at **every** fixed phase.

At contact use the same four names A, C, D, E for rays r through
r−3. On this ray's hop, the load turns the disagreement into the
literal A. A zero tells the scan to proceed. A one ends it at r.
The [write](../../../Rule30/QuickLibraryRankRead.lean) always has the form

    A′ = NOT A
    C′ = C XOR NOT A
    D′ = D XOR A

Call the selected write V. In the first read, E takes an XOR with V
and a fixed sign. The selected bit from the previous visit, U, then
reappears on its own ray. E takes another XOR with U and a second
fixed sign. At the joint read U and V are present simultaneously.
They make E toggle by OR(U,V), then by NAND(U,V). The older value
therefore determines which tick can distinguish the newer one.

| U | First toggle | Second toggle |
| --- | --- | --- |
| 0 | V | 1 |
| 1 | 1 | NOT V |

The [calendar](../../../Rule30/QuickLibraryRankPlan.lean) uses the spatial
residue and two incoming command bits. The later reads also use
the current branch and fixed coefficients of the three-ray return
map. All these dates are offsets of at most 160 from contact. The
[kernel check](../../../Rule30/QuickLibraryRankGate.lean) covers 52 incoming
profiles, all 16 receiver states and every recall form. The
[return law](../../../Rule30/QuickLibraryRankLoop.lean) identifies the old
bit for every visit on the actual trajectory. The
[joint read](../../../Rule30/QuickLibraryRankPair.lean) proves the two
toggle equations and their single-cell dependence.

## What survives from one visit to the next

Compare the selected writes at visits 2m and 2m+1 with those at
visits 6 and 7. The [control theorem](../../../Rule30/QuickLibraryRankControl.lean)
gives the result for the next launch at visit 2m+2.

* If the first member differs, the comparison stops at r−1.
* If only the second differs, it stops at r−2.
* If both agree, the comparison passes both records.

The reference pair is fixed for each address. It enters the
description of the observations only. Any two desired values for
the joint read on the successful clock phases can be encoded by
changing only the two initial data sites. All other input sites
stay intact. A separate [edit test](../../../Rule30/QuickLibraryRankEdit.lean)
reverses just one actual selected write in an otherwise successful
run. The first discrepancy then occurs on that edited ray, however
far the original comparison travelled.

For arbitrary k ≥ 0 the launch at visit (2m+1) × 2^(k+3) reaches
r(n+k+3) on the unmodified run. This is precisely visit 2m+1 of
the next chosen receiver. The [timing proof](../../../Rule30/QuickLibraryRankLink.lean)
places both joint toggles of the sender before that contact. The
receiver's own two writes in turn control its following launch.
The [cascade](../../../Rule30/QuickLibraryRankChain.lean) permits two
arbitrary separations and four independently programmed write
values. The same comparisons recur infinitely often. A chosen
finite precision also recurs, by the [upper-ray return](../../../Rule30/QuickLibraryRankRange.lean).

The whole orbit still follows one fixed rank clock. A receiver
receives the same incoming command on repeated visits. Its write
choices alternate, and its three load bits return after four visits.
A general program still needs a way to change these repeated choices
while preserving a logical representation of the rest of memory.

## Reproduction

    lake build Rule30.QuickLibraryRank
    make orbit_fast
    python3 -m research quick_library_rank 00 --rounds 8
    python3 -m research quick_library_rank 01 --rounds 4
    python3 -m research quick_library_rank --comparisons
    python3 -m research quick_library_rank --receiver 111 --diagnostic
    python3 -m research quick_library_rank --check --diagnostic
    python3 -m unittest discover -s tests -p test_quick_library_rank.py

The native runner replayed all 832 receiver inputs and 3,328 recall
cases, including the separate single-cell tests. These local replays
use actual travelling signals and evaluate all possible choices
of the fixed coefficients. They do not wait for the large return
periods. The unbounded statements depend on the Lean proofs.
