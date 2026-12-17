# Three contacts for a reversing two-counter loop

The [open Swift receiver](../solo/README.md) can reuse the
same three contacts on every turn of a specific six-instruction CM2
program. Its physical register, pickups and output logic work for
arbitrary eastern data. Running the program indefinitely requires
an additional property. The returning bits must keep matching the
pending queue in order.

Two experiments separate these questions. On a common ten-cell
eastern patch two different inputs complete nine and seven ordered
turns respectively. In a second experiment **every site east of an
eight-cell input packet starts low**. Two later lamp values recover
the complement of the input, even though the entire packet and
western side agree between inputs before the second echo. The
finite raw measurements in this note are Python results. The Lean
files state exactly which of those measurements their conclusions
use.

## The physical rule

One turn takes P = 69537 Rule 30 ticks. The register q starts low.
In the reflected installation the destination table is (4,4,4,0).
At turn j let r be site 220 at tick Pj and let b be its complement.
The register on the next turn is ¬q OR b.
[The contact calculation](../../../Rule30/PentaTollSwiftBootSoloBouncePhysical.lean)
works on every turn, including turns after the queue test fails.

| Contact | Site | Offset into turn | Level | Append when high |
| --- | --- | --- | --- | --- |
| Low | 3 | 345 | ¬b | 0 |
| High | 4 | 347 | q AND b | 1 |
| Zero | 3 | 347 | ¬q AND ¬b | 1 |

The last two cannot both be high. In order of (q,b) = 00, 01, 10,
11 the words are 01, empty, 0, 1. A reversal report requires a high
zero contact followed by a high low contact on the next turn.
Both readings use **site 3**, precisely 69535 ticks apart. The
[station clock](../sync/README.md) adds forty fixed readings
of site −5590. With this clock, `report_iff` identifies the reports
among **all** ticks. No date or instruction pointer drives a probe.

Equivalently the listener can keep one train of high pulses.
Use the fixed clock to admit just the site-3 samples at offsets
345 and 347. A **gap of 69535 ticks between consecutive admitted
highs** detects exactly the reversal report.
[Pulse.detector](../../../Rule30/PentaTollSwiftBootSoloBounceGap.lean)
proves this equivalence at all ticks, independently of queue order.
Intervening raw highs outside the two clocked contacts are ignored.
Under infinite ordering,
[Infinite.spacing and Infinite.column](../../../Rule30/PentaTollSwiftBootSoloBounceReports.lean)
give arbitrarily late such gaps with increasing report separations
and exclude eventual periodicity of the unfiltered site-3 column.

For the direct table (4,4,0,4) take b = r. The same expressions
are available at (site, offset) = (2,344), (2,345), (3,348).
The direct report consequently uses two sites.

## The queue and its source program

Use W(X,Y) = 1^X 00 1^(Y+1) 0. Check the head against b, discard
it and append the contact word. This describes a check on the
finished raw orbit. There is no writer at the station.

* A [positive sweep](../../../Rule30/PentaTollSwiftBootSoloBounceFIFO.lean)
  consumes X+Y+4 symbols and gives W(X−1,Y+1). No report occurs.
* At X = 0 the first two symbols alone send 01 and 0. The unconsumed
  suffix followed by 010 is W(Y+1,0). The roles of the two physical
  counters interchange. The first of those two turns reports.
* Both operations finish with q low. Starting at W(0,Y), the
  [next report](../../../Rule30/PentaTollSwiftBootSoloBounceRun.lean) is
  2+(Y+1)(Y+5) turns later, and the new word there is W(0,Y+1).
  From Y = 0 the report starts are turns 0, 7, 21, 44, …

The [CM2 table](../../../Rule30/PentaTollSwiftBootSoloBounceMachine.lean)
is `[incY, decX 0, incX, decY 2, incX, decX 0]`. At PC 0 the
source is X and at PC 2 it is Y. A positive transfer takes two
instructions. At zero the reversal takes two instructions from
PC 0 and four from PC 2. Theorems `atZero` and `inside` match
pending words to the source program at the corresponding instruction
counts using **only the ordered prefix consumed so far**. The
program itself grows without bound. The existence of a single
physical row with unbounded ordered returns remains open.

## Two inputs on the same short patch

Install highs at 221, 223, 224, 225, 226, 227 and 230. All higher
sites start low. Only site 220 changes between runs. The fixed
western supply is independent of both inputs and of the future
queue. Each reported tick is the time of the second high in the
pair.

| X, Y | Site 220 at turns 0–10 | Ordered turns | Pending at failure | Confirmations within the ordered prefix |
| --- | --- | --- | --- | --- |
| 0, 0 | 11011011111 | 9 | 110010 | 69882, 556641 |
| 1, 0 | 01101111111 | 7 | 110010 | 417567 |

The first row reverses at turns 0 and 7. In between it makes a
positive transfer. The second row starts with the positive transfer
and reverses at turn 5. Both arrive at W(2,0). Both then fail
because the pending head is 1 and the next b is 0. In particular
the second row also lights the pair ending at tick 556641, **after**
its queue has failed. A pair alone cannot certify a valid run.

[Measured](../../../Rule30/PentaTollSwiftBootSoloBounceMeasured.lean) asks
only for nine and seven raw site-220 readings on finite cones.
[Shared.report and Shared.route](../../../Rule30/PentaTollSwiftBootSoloBounceShared.lean)
give the dates and a path of differing cells. At turn 1 the two
rows agree everywhere through site 220. At turn 2 they differ again
at site 220. The path from the single varied site must therefore
pass through a site strictly east of 220.

[Reversing.lag](../../../Rule30/PentaTollSwiftBootSparseLag.lean)
explains the shared suffix. For a single patch that succeeds for
n+2 turns on X=0 and n on X=1, every turn boundary k<n of
the second orbit agrees **through site 220** with boundary k+2
of the first. After the first reversal the two pending words and
phases coincide. The queue test forces the same head and emissions
on the next turn, so the agreement continues through the tested
horizon.

The [shared search](../../../Rule30/PentaTollSwiftBootSparseBounce.lean)
examines at most B extra eastern highs for **both** initial counts.
It takes the maximum of their two candidate-dependent causal
bounds at the first failed horizon. Passing every finite horizon
with one fixed B would imply a single finite patch with both
returns forever, even if the individual witnesses changed with
the horizon. The converse holds as well. No such B is known.

The longest direct run used **seven distant markers**. Its common
sites are 223 through 228 inclusive. With additional highs at
111947, 123757, 188406 and 199852 it reads 0010010001100111.
Fourteen heads match. The fifteenth fails against pending 010011.
There are two confirmations, at ticks 69881 and 556640. With
only the first two distant markers the first nine heads still
match. Removing 123757 as well leaves eight, and removing all
four leaves six.

Adding 224607, 264981 and 283183 to the four-marker row gives
001001000110010100011111. The first **18** heads match, then the
pending word 110001 disagrees with the next pickup. Only the first
two reports are valid. A third pair ending at tick 1252010 uses a
pickup that failed the order test. These longer runs use a different
installation and do not demonstrate independent generation of those
markers.

## Starting directly at a packet

Reset the time origin so the burst packet is present at tick 0.
The reflected western supply ends at site −1. The packet at sites
0 through 7 is the little-endian encoding of 78 for B = 0 or
26 for B = 1. Only sites 2, 4 and 6 vary. The first low contact
is now site 3 at tick 1. Further pickups occur at site 220 on
ticks Pj−344 for j ≥ 1.

[Pulse.recover](../../../Rule30/PentaTollSwiftBootSoloBouncePacket.lean)
says that **one high** at the first pickup restores the entire
western supply and a fresh packet at tick 2P. Its data bit is
the second pickup. This theorem allows any initial data at and
beyond site 8.

### Reusable contacts at arbitrarily late dates

[Active.late and Active.nextVisit](../../../Rule30/PentaTollSwiftBootSoloBounceCycle.lean)
apply **without a queue or pickup hypothesis**. Detect an active
visit by the forty clock readings relative to the packet and a
high at site 5. Every interval of 139074 ticks contains a visit.
At one such tick t the site-3 bit at t+1 and site-4 bit at t+3
are complementary. If the former is low, the next visit starts
at t+69537. If it is high, the next starts at t+139074. The
clock excludes any intervening visits in either case.

The packet and supply therefore keep generating reusable physical
contacts, even with an initially blank east. This timing law lets
a listener recover the emitted bit from the gap alone. Which
bits return, and whether they agree with a queue, are additional
questions.

### Return to site 5 on every turn

On this same station the NAND of q and r appears on site 5 one
tick after the start of each packet. It returns to site 5 exactly
69536 ticks later and supplies the next register value. The
[one-place queue](../ripple/README.md) holds on **every
turn** with arbitrary eastern data. It also supports a binary
counter interpretation under a separate ordered-input test.

[Pulse.three](../../../Rule30/PentaTollSwiftBootSoloBounceOne.lean)
reduces a reversal report to the clock and three readings of
site 5. In packet coordinates they are low at offset 0, high at
offset 2 and low at offset 69538. In the original coordinates
add 344 to each offset. The equivalence holds at every tick.

### Two echoes from a blank east

Start every site ≥8 low. The table includes B as the first bit.
The ordinary raw replay also checks the eight packet cells and
the physical contacts at each turn.

| B | B followed by 16 raw pickups | Ordered heads for W(1−B,0) |
| --- | --- | --- |
| 0 | 01111110111111111 | 3 |
| 1 | 11011010111111111 | 7 |

[Echo.lamp](../../../Rule30/PentaTollSwiftBootSoloBounceBlank.lean)
uses just the first five pickups for each input. Site 3 at ticks
1+Pj for j = 0 through 5 reads **B, 1, ¬B, 1, 1, ¬B**.
At 2P the regenerated packet carries ¬B. At 4P both packets carry
1 and the complete rows agree through site 7. The next pickup
still distinguishes the inputs. `Echo.first` and `Echo.last`
force paths from one of the original packet cells through newly
generated eastern differences. Neither proof singles out a
particular contact as the unique carrier.

### Two separate inputs

A second fresh-row test uses a fixed background on sites 8–574.
Prepare it once from the short patch with site 220 high by taking
344 Rule 30 steps. This preparation needs no later western turns.
Set site 29 to ¬A and install B in the packet. There are no
changes after the run starts.

| A | B | B followed by nine raw pickups | Ordered heads |
| --- | --- | --- | --- |
| 0 | 0 | 0110111111 | 7 |
| 0 | 1 | 1111111111 | 2 |
| 1 | 0 | 0111110111 | 3 |
| 1 | 1 | 1101101111 | 9 |

All four rows agree through site 220 at tick 69193. At tick
139074 the regenerated packet carries **NAND(A,B)**. Site 3
reports B at ticks 1 and 3, then NAND(A,B) at ticks 139075 and
139077. [Nand.signal, .side and .packet](../../../Rule30/PentaTollSwiftBootSoloBounceGate.lean)
use eight raw pickup values. They give the result and an eastern
path for each operand separately. The two off-diagonal rows test
whether one operand alone suffices. This experiment leaves the
new eastern background unconstrained, so it gives no guarantee
that another NAND would follow.

## Replay

Build `orbit_fast` and `preload_fast` first. Each command uses a
finite prefix of the fixed western supply long enough for the
requested observations.

```sh
python3 -m research penta_toll_swift_boot_down 0 221 223 224 225 226 227 230 --reflect 0 --turns 10
python3 -m research penta_toll_swift_boot_down 1 221 223 224 225 226 227 230 --reflect 0 --turns 10
python3 -m research penta_toll_swift_boot_down 0 223 224 225 226 227 228 111947 123757 188406 199852 --bounce 0 --turns 15
python3 -m research penta_toll_swift_boot_down 0 223 224 225 226 227 228 111947 123757 188406 199852 224607 264981 283183 --bounce 0 --turns 23
python3 -m research penta_toll_swift_boot_packet --blank --turns 16
python3 -m research penta_toll_swift_boot_packet
```
