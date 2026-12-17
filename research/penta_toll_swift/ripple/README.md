# Binary arithmetic on a returning Rule 30 bit

**Site 5 returns one bit on every turn, for any eastern data.** The
returned bit carries a binary addition between turns. A second test asks
whether the incoming data read back the complete string of output bits
in order. That test succeeds for a finite time in the experiments below.
One row counts from 0 to 4 before its first mismatch.

The [browser replay](../../../docs/counter-feedback.mjs) shows the measured input,
the physical output and the pending queue separately. Its two counters
A and B are X and Y in the program below.

## The unconditional return

Use the reflected [packet station](../bounce/README.md) with
period P = 69537 and destination table (4,4,4,0). The fixed western
supply occupies sites through −1. The first packet at sites 0 through
7 encodes the integer 238 or 50 in little-endian order, according as
the first input bit is 0 or 1. Both packets start with carry 1. In the
experiments every site from 8 onward starts low except for the listed
highs. The initial row then evolves by ordinary Rule 30 without writes.

On each turn j, read q at site 5 and r at site 4 at tick Pj. After
the first turn r is also the bit that was at site 220 at tick Pj−344.

| Tick | Site 5 |
| --- | --- |
| Pj | q |
| Pj+1 | NAND(q,r) |
| Pj+2 | q XOR r |
| P(j+1) | NAND(q,r) |

[Active.equations and Active.returned](../../../Rule30/PentaTollSwiftBootSoloBounceCell.lean)
prove the gate values and the **69536-tick return** of the value
at Pj+1 to the same site. This one-place queue works even if the
longer queue below fails.

## Reading binary digits

Each digit b is followed by a flag f. A high flag means more digits
follow. The final flag is low. Digits come least significant first.

| Value | Digit and flag pairs |
| --- | --- |
| 0 | 00 |
| 1 | 10 |
| 2 | 01 10 |
| 3 | 11 10 |
| 4 | 01 01 10 |
| 7 | 11 11 10 |
| 8 | 01 01 01 10 |

Read b on the even turn and f on the following odd turn. The even
turn sends the bit at site 5 at offset 2, namely q XOR b. The odd
turn starts with q′ = NAND(q,b). Read its four contacts in time
order and append a bit for each high.

| Site | Tick within odd turn | Level | Bit sent when high |
| --- | --- | --- | --- |
| 2 | 1 | q′ AND f | 1 |
| 3 | 2 | ¬q′ | 1 |
| 3 | 4 | ¬q′ AND ¬f | 1 |
| 0 | 6 | ¬f | 0 |

With f high, the odd turn sends 1 and the next carry is q AND b.
With f low, carry resets to 1 for a new word. The odd turn sends
0 unless q AND b is high. In that case it sends 110 to extend
the word by one digit. [The contact proof](../../../Rule30/PentaTollSwiftBootSoloRipple.lean)
uses no assumption about the order of the inputs.

To check order, compare the two readings of site 4 with the first
two bits of the pending queue. On agreement, remove those two bits
and append the measured output. Stop on the first mismatch. This
check happens after measurement and has no influence on the orbit.

[The queue proof](../../../Rule30/PentaTollSwiftBootSoloRippleFIFO.lean)
shows that a full ordered word increments its integer by one.
[The repeated pass proof](../../../Rule30/PentaTollSwiftBootSoloRippleRun.lean)
gives the boundary after any number of completed increments. A
single row passing the test forever would require unbounded storage.
Whether such a row exists remains open.

Each input bit can also be recovered **on any one site from −6
through 6**. [The sampling proof](../../../Rule30/PentaTollSwiftBootSoloRippleStrip.lean)
uses site 5 at offsets 0 and 2 by XOR, and one reading at every
other location. For example site −6 at offset 13 reproduces the
input. This part holds on all turns regardless of order.

Infinite order would produce arbitrarily long runs of high
continuation flags ending in a low. Given a candidate period r
and starting index m, the word after 2^(m+r) increments has
more than m+r digits. Its last flag disagrees with the flag r
positions earlier. [The column proof](../../../Rule30/PentaTollSwiftBootSoloRippleColumn.lean)
consequently rules out eventual periodicity of every one of the
thirteen raw columns and of the upstream pickup at site 220,
assuming infinite order. Every adjacent pair farther east would
also have at least one aperiodic member.

## Decrement and the two-counter program

Complementing the **digits alone** gives a second reading of a word
of width L and ordinary value V. Its value is then 2ᴸ−1−V. The
same physical rule decrements this value while it is positive.
[The zero test](../../../Rule30/PentaTollSwiftBootSoloRippleZero.lean)
is a high at site 3, offset 4 of the last odd turn. It is exact
at a successfully ordered word with initial carry 1. A countdown
stops there. Its overflow output is still visible on the row.

The program is `[incY, decX 0]`. It increments Y, then decrements
X and jumps back if X was positive. On zero it leaves the table.
The final state has X = 0 and Y increased by the initial X plus one.

### Two counters in one word

For **X+Y = 2ᴸ−1**, store both counters in one word of L digits.
Read Y directly and X by complementing each digit. One successful
pass simultaneously increments Y and decrements X if X was
positive. When X reaches zero the next pass increments Y once
more and overflows. The first overflow reports halt at the same
site-3 contact. X remains zero in the halted state.

[shared, firstHigh and finish](../../../Rule30/PentaTollSwiftBootSoloRippleShared.lean)
prove the source states, the exact first report and the final
queue, assuming just L × (X+1) ordered pairs. The initial row
with highs at 8 and 11 shows **both branches**. It reads 00 then
10 and sends 10 then 0110. The register pair (X,Y) changes from
(1,0) to (0,1), then halts at (0,2). Site 3 is low at tick 69541
and high at 208615. `shortTest.transfer` requires just four raw
site-4 readings on the finite cone. The conservation condition
on the initial values restricts which pairs can use this encoding.

### Arbitrary inputs in one word

There is also a one-word encoding for every pair X,Y. Take **L =
X+Y+1** digit positions, encode X by complemented binary digits,
and recover Y as L−1−X. The width is available from the flags
alone. While X is positive its decrement preserves L and therefore
increments Y. At zero the extra digit at overflow gives the final Y
as the new width minus one. [Total.pass and Total.stop](../../../Rule30/PentaTollSwiftBootSoloRippleTotal.lean)
prove the queue and source correspondence through the required
L × (X+1) ordered pairs, with the same first-high test.

This choice uses linear space in the sum. In fact, at fixed X the
width must distinguish all Y values in **any** injective one-word
encoding that keeps X in the complemented digits. Among Y from
0 to n at least one width is at least n+1. [Total.lower](../../../Rule30/PentaTollSwiftBootSoloRippleCapacity.lean)
proves this restricted lower bound.

Try the two site-30 runs in the browser. They start at X = 1 and
Y = 0, encoded as 01 10. Select the last pair and toggle site 30
in the initial row. The first seven site-4 readings agree. With
the initial high, the eighth bit is low and the second pass
finishes. The queue becomes 01 01 10 and site 3 signals halt
at 486763. With site 30 low, the eighth bit is high. This fails
the order check and the same contact stays low. Every other bit
of the two initial rows agrees. [test.transfer](../../../Rule30/PentaTollSwiftBootSoloRippleCapacity.lean)
uses the eight finite site-4 readings for the high case.

[The paired control](../../../Rule30/PentaTollSwiftBootSoloRippleControl.lean)
uses eight readings on each row. During the first six pickups,
at ticks 69193 through 416878 spaced by P, both orbits agree
**everywhere through site 220**. Their next pickup at 486415
differs. For each of the six intervening dates, a connected path
of differing cells from the initial site 30 to that last pickup
must pass strictly east of 220. At 416878 the intermediate site
is between 221 and 69757. This proves that the distinguishing
information has traveled into newly generated eastern cells.
It does not identify an emitted bit as the unique cause of the
later pickup.

[The sparse search](../../../Rule30/PentaTollSwiftBootSparseRipple.lean)
tests finitely many possible added highs for a given budget and
horizon. Its search bound comes from the last upstream pickup on
the current candidate's own orbit. For an initial digit word,
passing every finite horizon with a fixed budget would imply
one finite patch supporting that binary count forever. A new
witness may be chosen at each horizon in the premise.

[Binary.minimum and Binary.endOfRun](../../../Rule30/PentaTollSwiftBootSparseRippleBudget.lean)
give an exact finite threshold from the control readings. Starting
from 01 10, the blank east passes exactly three pairs
and **one added high is necessary and sufficient for four pairs**. Every
successful four-pair patch has a high at some site from 8 through
486635. The extra site 30 that succeeds for four pairs does not
sustain an ongoing binary increment. The additional site-4 reading
at tick 556296 is 1, whereas the next pending bit is 0. The
two-counter program has already halted by then.

### Independent words

For independent counters put ordinary Y first and complemented X second.
Supply Y with enough digit positions to hold Y+X+1.

Let d = (width of Y + width of X) × (X+1). Assuming the first d
pairs pass the order test, [round](../../../Rule30/PentaTollSwiftBootSoloRipplePair.lean)
and [track and signal](../../../Rule30/PentaTollSwiftBootSoloRippleMachine.lean)
match the source at each pass and give the first high on the fixed
sampling schedule of site 3 at ticks 139074j+69541. That high has
j = d−1 and corresponds to exactly 2(X+1) instructions. Other raw
ticks at site 3 are outside this test. The two-word experiment below
exercises the zero branch. A physically ordered positive transfer
for this independent encoding remains a separate question.

## Measurements

The first row below has just seven adjacent highs beyond the
packet. Each row shows the site-4 pairs through the first mismatch
or the zero report. The last four readings use **one identical
physical row** with different choices of queue or decoding.

| Initial reading | Eastern highs | Raw pairs | Pairs accepted | Result |
| --- | --- | --- | --- | --- |
| 0 up | 12 through 18 | 00 10 01 10 11 10 11 | 6 | 0 → 1 → 2 → 3 → 4 |
| 2 up | none | 01 10 11 11 | 3 | 2 → 3 |
| 7 up | 10 | 11 11 10 11 | 3 | 7 → 8 |
| X = 1, Y = 0 by width | 30 | 01 10 11 10 | 4 | (0,1) → halt (0,2) at 486763 |
| X = 1, Y = 0 by width | none | 01 10 11 11 | 3 | (0,1), then mismatch |
| 0 up | 8, 11 | 00 10 01 11 | 3 | 0 → 1 → 2 |
| 1 down | 8, 11 | 00 10 | 2 | 1 → 0, report at 208615 |
| X = 1, Y = 0 shared | 8, 11 | 00 10 | 2 | (0,1) → halt (0,2) at 208615 |
| X = Y = 0 independent | 8, 11 | 00 10 | 2 | Y → 1, halt at 208615 |

For the first row the successive pending words are 00, 10, 0110,
1011, 1110, 1001 and 010110. The seventh pair reads 11 while the
pending head is 01. Site 3 reports carry overflow at ticks 208615
and 764911. [Test.ordered and Test.final](../../../Rule30/PentaTollSwiftBootSoloRippleTest.lean)
derive the four completed increments and the final pending word
from twelve site-4 readings on a finite cone. Those readings are
Python measurements. They remain explicit hypotheses in Lean.

## Reproduction

Build `orbit_fast` and `preload_fast` first. The following commands
replay each row from its initial conditions.

```sh
python3 -m research penta_toll_swift_boot_ripple 0 12 13 14 15 16 17 18 --pairs 7
python3 -m research penta_toll_swift_boot_ripple 2 --pairs 4
python3 -m research penta_toll_swift_boot_ripple 7 10 --pairs 4
python3 -m research penta_toll_swift_boot_ripple 0 8 11 --pairs 4
python3 -m research penta_toll_swift_boot_ripple 1 8 11 --down --pairs 2
python3 -m research penta_toll_swift_boot_ripple 1 30 --total 0
python3 -m research penta_toll_swift_boot_ripple 1 --total 0
python3 -m research penta_toll_swift_boot_ripple 1 8 11 --shared 0
python3 -m research penta_toll_swift_boot_ripple 0 8 11 --move 0
python3 scripts/site/counter-feedback.py --check
node tests/site/test_counter_feedback.mjs
```

The browser data consist of 51 windows, each 52 adjacent cells at
sites −20 through 31 on a packet date. The generator also checks
the upstream pickup, packet and output contacts on the full orbit.
The browser evolves the interior of each window another nine ticks
and reads the contacts directly. The Node test checks these local
steps independently against the Rule 30 truth table.
