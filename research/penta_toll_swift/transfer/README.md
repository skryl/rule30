# Alternating physical transfers between two counters

The [decrement station](../grow/README.md) has a second
zero contact 52 ticks after the first. Counting both contacts
changes a shrinking word into a queue which can restart itself
after a zero. One raw experiment below shows two consecutive
transfers and another shows a restart followed by a transfer.
A proof of correct physical returns through **all** restarts
remains open.

See also the [six-instruction loop](../bounce/README.md),
which restarts in two turns on a different phase controller.

Lean proves the following conditional result for a specific
twelve-instruction CM2 loop. If the site-220 pickups consume the
initial word and successive emitted words in order, then both
counters reach arbitrarily large values on alternating sweeps.
A pair of high samples from **site 3 alone** recurs with known
increasing gaps. Even the unsampled site-3 column cannot be
eventually periodic on such an orbit.

## The four contacts

Let P = 69537. At the beginning of turn j the new bit b is the
level of site 220 at time Pj. Take the destination table (0,4,0,4).
The [controller](../../../Rule30/PentaTollSwiftBootSoloPhase.lean) begins
with q low and from then on keeps the previous pickup in q.
The western program stays the same for every turn and every input.

| Site | Offset from Pj | High exactly when | Symbol sent if high |
| --- | --- | --- | --- |
| 2 | 344 | b = 0 | 0 |
| 2 | 345 | q = b = 1 | 1 |
| 3 | 348 | q = b = 0 | 1 |
| −21 | 400 | q = b = 0 | 1 |

For all four cases [Transfer.live](../../../Rule30/PentaTollSwiftBootSoloTransfer.lean)
proves these contact levels for every turn on the ordinary orbit.
The second copy of the zero contact follows from the packet at
the fourth internal frame. A low contact sends no symbol. The
word emitted on a turn is therefore determined by the pair (q,b).

| 00 | 01 | 10 | 11 |
| --- | --- | --- | --- |
| 011 | empty | 0 | 1 |

The queue test begins with a specified binary word. At every turn
it compares the head with the actual pickup, deletes the head and
appends the word sent by the four raw contacts.
[Transfer.Valid](../../../Rule30/PentaTollSwiftBootSoloTransferFIFO.lean)
expresses this check on a finite sequence of turns. The queue is
accounting for the observed bits. It supplies no inputs to the
evolving row. [Phase.contacts](../../../Rule30/PentaTollSwiftBootSoloPhaseTest.lean)
proves that the finite western prefix used for a test preserves
all four readings within its horizon.

## Moving a unit

Write W(a,b) for a ones, 00, b+1 ones, then 0. For example,
W(2,0) is 110010. Its width is a+b+4. At a boundary q is low.

If a is positive the entire emitted word is W(a−1,b+1). The
first one of each field is suppressed. The second low of the
double delimiter sends 011, restoring the lost one of the
second field and adding one more.
[Starts.send](../../../Rule30/PentaTollSwiftBootSoloTransferWord.lean)
also proves the width is preserved and the phase resets low.

Sample site 3 at Pj+348 for all j. In a positive transfer only
the second low of the double delimiter gives a high sample.
At zero, the first two pickups are both low and both give high
samples. An observer needs only two consecutive samples and no
knowledge of the width or boundary dates.
[Sync.twice](../sync/README.md) implements this test at
every tick with one fixed spatial detector used twice, exactly
69537 ticks apart. Its first hit gives the starting tick of the
pair. The second confirms it, 348 ticks before the second site-3
contact.

[Transfer.physical](../../../Rule30/PentaTollSwiftBootSoloTransferRun.lean)
gives the queue state after each transfer of the loop
`incY, decX 0`. The first high pair starts at turn a(a+b+4).
This statement needs only a(a+b+4)+2 successful comparisons.
The second sample confirms the report one turn later. The final
zero branch of this two-instruction source program increments Y
once more and exits.

## The same circuit starts again

At a zero report the queue is W(0,b). Follow it for b+8 turns
without stopping. The first b+4 turns consume W(0,b) and send
0110 followed by b+2 ones and a low. The next four consume 0110
and send 01110. The pending word is now **W(b+2,2)** and the
phase is again low. [Transfer.turnaround](../../../Rule30/PentaTollSwiftBootSoloTurnaround.lean)
proves the transition and excludes any additional pair during it.

It takes b+2 transfers of width b+8 to reach W(0,b+4). Thus
the [gap](../../../Rule30/PentaTollSwiftBootSoloCadence.lean) between
successive pair starts is exactly (b+3)(b+8) turns. With b = 0
the first four predicted starts are at turns 0, 24, 108 and 284.
Each finite claim needs only the corresponding finite ordered
prefix. The [infinite result](../../../Rule30/PentaTollSwiftBootSoloRecurrence.lean)
uses the ordered head test for all turns. The growing gaps exclude
every eventual period of the pair signal, hence also every
eventual period of the raw column.

### Where the count is stored

Compare two successful rounds with the same first count a and
different second counts b < c. All pickups agree up to turn
a+b+3, when the shorter word ends in a low and the other still
has a high. At every earlier turn the entire row through site 220
is identical in both runs. If d turns remain to that first
difference, [Transfer.path](../../../Rule30/PentaTollSwiftBootSoloStore.lean)
finds a chain of actual differing cells from a site in
[221, 220+69537d] to the differing pickup. This forces storage
in a finite eastern region capable of reaching the station.

The theorem applies to the first two rows of the table below.
Under the infinite return hypothesis, `Transfer.returns` gives
the same conclusion for **any two report times of one orbit**.
A moving difference escaping to the right would not by itself
suffice.

### Source program

The [alternating CM2 program](../../../Rule30/PentaTollSwiftBootSoloAlternating.lean)
is shown below. Each row is an instruction in fall-through order.

| Address | Instruction | Address | Instruction |
| --- | --- | --- | --- |
| 0 | incY | 6 | decY 5 |
| 1 | decX 0 | 7 | incX |
| 2 | incX | 8 | incY |
| 3 | incX | 9 | incY |
| 4 | incY | 10 | incY |
| 5 | incX | 11 | decY 0 |

Address 0 reads W(X,Y) and address 5 reads W(Y,X). Positive
transfers take two instructions. The zero branches take five
and seven instructions respectively and swap the direction.
`Alternating.atZero` identifies the source state at a report
boundary. `Alternating.inside` covers every intervening transfer.

[The bounded edit criterion](../../../Rule30/PentaTollSwiftBootSparseAlternating.lean)
would suffice for this infinite behavior. With one budget B, let
each test of n turns choose at most B high cells among the first
69537n sites east of 220. If some choice passes at **every** n,
one fixed finite patch passes for all n. B may depend on the input
and the positions may change between experiments. No such bound
has been proved for arbitrarily long tests.

## Finite raw experiments

Site 220 is high precisely when X is positive. The listed sites
are the only additional highs on the blank eastern background.
All of these use the same western program.

| X,Y | Additional high sites | Pickups including one extra | Successful turns | First pair confirmed at tick |
| --- | --- | --- | --- | --- |
| 1,0 | 225,226,227,103260 | 10010001 | 7 | 417570 |
| 1,0 | 225,226,227,103260,141666 | 10010001100 | 10 | 417570 |
| 1,1 | 225,228,99232 | 100110001 | 8 | 487107 |
| 1,1 | 225,228 | 100111111 | 5 | none in 8 turns |
| 2,0 | 223,79620,118287,140729,173129,199187,226476 | 110010100110001 | 14 | 904329 |
| 2,0 | 223,79620,118287,140729,173129,199187 | 110010100110011 | 13 | none in 14 turns |
| 0,0 | 221,222,226,229 | 00101111101 | 4 | 69885 |
| 0,0 | 221,222,226,229,86930 | 00100110111 | 10 | 69885 |
| 0,0 | 221,222,226,229,86930,147677 | 00100110110011111 | 15 | 69885 |
| 0,0 | 221,222,226,229,86930,147677,286131 | 001001101100111011 | 17 | 69885 |

The longer (1,0) row reads both the complete original word 10010
and the complete returned 00110. In the first (2,0) row the two
six-turn blocks are 110010 then 100110, representing (2,0) then
(1,1). The emitted word after the second block is 001110 for
(0,2). Its first two zeros confirm the branch. Removing only
site 226476 changes the second zero to a one.

The final row consumes 0010 then 0110, so the first restart is
complete after eight turns. It returns the entire 11001110 for
(2,2). This sends 10011110 for (1,3) and the first high returns
correctly. Turn 17 then gives a one where the first delimiter was
required. The first pair by itself certifies only the local zero
event. In particular it is already present on the shorter row
which fails on turn 4.

Build `orbit_fast` and `preload_fast` first. The traces are measured
on a single unmodified orbit per command. Lean does not evaluate
these large finite cones.

```sh
python3 -B -m research penta_toll_swift_boot_down 1 225 226 227 103260 --move 0
python3 -B -m research penta_toll_swift_boot_down 1 225 226 227 103260 141666 --move 0 --turns 10
python3 -B -m research penta_toll_swift_boot_down 1 225 228 99232 --move 1
python3 -B -m research penta_toll_swift_boot_down 1 225 228 --move 1
python3 -B -m research penta_toll_swift_boot_down 2 223 79620 118287 140729 173129 199187 226476 --move 0
python3 -B -m research penta_toll_swift_boot_down 2 223 79620 118287 140729 173129 199187 --move 0
python3 -B -m research penta_toll_swift_boot_down 0 221 222 226 229 --move 0 --turns 10
python3 -B -m research penta_toll_swift_boot_down 0 221 222 226 229 86930 --move 0 --turns 10
python3 -B -m research penta_toll_swift_boot_down 0 221 222 226 229 86930 147677 --move 0 --turns 16
python3 -B -m research penta_toll_swift_boot_down 0 221 222 226 229 86930 147677 286131 --move 0 --turns 17
```
