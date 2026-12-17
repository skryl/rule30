# Two successive pickups from the eastern half of one Rule 30 row

[Lean verifies](../../../Rule30/PentaTollEyeLatchDouble.lean) that one fixed
finite program on ordinary Rule 30 returns a pair of bits
to sites 5 and 4 twice. At the first return both bits have their
original values. At the second, the control is their XOR and the data
bit is the old control. This is a permutation of all four inputs.
The second instruction uses the first pickup.

**Scope.** All four two-turn results and the effect of a single edit
on the later control bit are kernel checked. There is no claim that
this permutation repeats indefinitely or that these cells implement
the unbounded delivery law of the [stationary receiver](../eye/README.md).

## Initial row and readings

Use the [Toll](../overview/README.md) controller with a 312-cell receiver.
On the west load two instructions, HOLD and XOR. On the east put
`000010110100100100000001111111` at sites 8 through 37. Continue both
outer ends with zeros. Only the packet at sites 0 through 7 varies.
The pair in the table is written in the order control q, data b.
Packets are written in increasing site order.

| q b | Initial packet | Launch at 10,205 | Pair at 69,537 | Launch at 79,742 | Pair at 139,074 |
|---|---|---|---|---|---|
| 00 | 01110010 | 0 | 00 | 0 | 00 |
| 01 | 01011000 | 0 | 01 | 4 | 10 |
| 10 | 01110111 | 4 | 10 | 4 | 11 |
| 11 | 01001100 | 4 | 11 | 0 | 01 |

Each launch is a packet at sites −4707 through −4700. Both pickups
are at site 220, at ticks 69,193 and 138,730. Across all four inputs
the first pickup gives b and the second gives q. After each pickup
the row has 344 more ticks to reconstruct the pair. Nothing reads or
edits the row to make these transitions happen.

At each pickup look back 87 ticks and record the 312 receiver sites
from −146 through 165 plus the rest of the pickup cone through 307.
The 312 sites agree in all cases. Group by equal launch state.

* During HOLD compare 00 with 01 and 10 with 11. At tick 69,106
  the first differences in these windows are at 217 and 229.
* During XOR compare 00 with 11 and 01 with 10. At tick 138,643 the
  first differences are at 226 and 238.

## What Lean checks

[Board](../../../Rule30/PentaTollEyeLatchBoard.lean) proves the four initial
rows agree outside the packet and are blank outside −139074 through 37.
The [explicit word](../../../Rule30/PentaTollEyeLatchWord.lean) gives the western
cells in 512-bit limbs. The replay tests compare it with the generated
HOLD and XOR program. The Lean result starts directly from that word.

For every input the kernel checks each [packed transition](../../../Rule30/PentaTollEyeLatchCone0.lean)
in segments of at most 1,024 ticks. The [table](../../../Rule30/PentaTollEyeLatchTable.lean)
also checks the full 312-cell face in both passes. [Exact](../../../Rule30/PentaTollEyeLatchExact.lean)
proves all the readings are valid for arbitrary continuations outside
the initial cone. The diagnostic orbit branches after 69,193 ticks.
Its only edit inverts site 220.

[Registers](../../../Rule30/PentaTollEyeLatchRegisters.lean) proves the raw
register positions, the launch table for both commands and the
erasure of the data distinction at **every** site west of −4699
on equal-control HOLD launches. [Pair](../../../Rule30/PentaTollEyeLatchPair.lean)
does the same for equal-XOR launches with both inputs reversed.
These results assume the appropriate loaded instruction at entry.

[Trail](../../../Rule30/PentaTollEyeLatchTrail.lean) applies when two initial
rows agree outside the packet, the 33 shared receiver sites at 133
through 165 agree 87 ticks before pickup, and the observed pickups
differ. In both passes there must be a connected path of differences
from an initial packet bit through a site in 166 through 307 to the
pickup. Every edge is [sensitive](../../../Rule30/PentaTollEyeLatchRoute.lean)
to a single predecessor flip in at least one of the two contexts.
The theorem concerns local sensitivity along the path. It does not
assume that each intermediate flip reverses the final answer.

## Replay and diagnostic edits

```sh
make orbit_fast preload_fast
python -m research penta_toll_eye_latch
python -m research penta_toll_eye_latch --edit 0
python -m research penta_toll_eye_latch --edit 1
python -m unittest discover -s tests -p test_penta_toll_eye_latch.py -v
```

The two edited trials invert one pickup cell immediately after
sampling it. For every input, editing the first reverses the next
launch and the final control bit. It can also disturb the second
pickup. Editing the second reverses the final data bit and leaves the
control alone. The tests also check a shorter HOLD example with an
entirely blank eastern suffix.

## An arbitrary continuation can use the result

[Link](../../../Rule30/PentaTollEyeLatchLink.lean) lets us choose the **entire**
western half of the row at tick 139,074, simultaneously for all four
inputs. The eight-site result is still present. This allows any next
ordinary or open station program to consume it. The choice is made
when the initial row is assembled.

Write T = 139,074. Across all four runs the pair at sites t−T and
t−T+1 is identical for every tick t before T. The first half follows
by causality. For the second half the [kernel checks](../../../Rule30/PentaTollEyeLatchSeal.lean)
compare all remaining 69,537 pairs directly. There is no need to
assume the other cells near that pair are equal.

Using this common trace, [Back](../../../Rule30/PentaTollEyeLatchBack.lean)
inverts the update west of the pair. It supplies one initial extension
at sites strictly west of −T for the requested terminal row. No bit
of the extension depends on q or b. It cannot affect the two pickups.

The replay tests also add a third instruction. HOLD launches q XOR b.
XOR uses the recovered old q and launches b. The third pickup itself
is unconstrained. The two-turn permutation is not a proven loop.

## An alarm that depends on the first pickup

[Encoding](../../../Rule30/PentaTollEyeLatchEncoding.lean) now gives a single
fixed pair of periodic tails with four possible initial packets.
After the two open turns, a [protected card](../../../Rule30/PentaTollEyeLatchDecision.lean)
copies the new control into its data bit and resets the control.
Every subsequent card regenerates that data bit. Thus the output
depends on a bit that actually returned from the east.

The [detector](../../../Rule30/PentaTollEyeLatchAutonomy.lean) looks for the
same Toll word at sites −23,669 through −5,223 twice, separated by
139,074 ticks. It can start at any tick, including during startup.
The second observation necessarily falls under the protected program.
The two observations agree at the scheduled hits because the later
cards regenerate the output. The kernel proves both claims below.

* On inputs 00 and 11 this detector never fires.
* On 01 and 10 it fires arbitrarily late.

A separate [causal check](../../../Rule30/PentaTollEyeLatchCausal.lean)
inverts just site 220 at tick 69,193. Starting at that tick the
very same detector gives the opposite classification on **all four**
inputs. The [repair proof](../../../Rule30/PentaTollEyeLatchRepair.lean)
checks that this change leaves the whole protected western controller
intact at tick 139,074. The altered packet contains
`(!(q XOR b), q OR !b)`. This edit is only a diagnostic.
The working XOR experiment runs without interventions.

```sh
python -m research penta_toll_eye_decision
python -m research penta_toll_eye_decision --invert
```

The fast replay samples the first three protected report dates.
The all-time conclusion comes from Lean. Indefinitely regenerating
one answer is weaker than indefinitely accepting new operands.
The [ordered return](../eye_fifo/README.md) needed for universality
remains open.
