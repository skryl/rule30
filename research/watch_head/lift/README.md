# A written bit changes the next arrival, indefinitely

One 74-cell patch sends a pulse through infinitely many new records.
At every contact it selects one of two adjacent addresses. The next
ordinary Rule 30 tick changes the normal write at that address and
preserves the normal write at its neighbor. Both choices recur.

**The new value affects subsequent control.** In every 313 ticks
after handoff there is a contact whose selected write matters to
the time of the very next contact. This holds without a limit on
the number of records. A diagnostic with just that write undone
would reach the next pair strictly earlier. The main orbit uses no
interventions.

The same seven-bit word `1100110` gives two exact tests. It occurs
somewhere if and only if the two input bits are both set. In that
case it first occurs at tick 12. An observer at any sufficiently
distant fixed station on the left also sees that word, somewhere
within 14 cells. The stationary first report can be arbitrarily late.

This is a one-way scan through a prepared periodic background.
The controller changes its own later timing. We have no general
encoding of a program in the blank records and no second pass
through independently editable addresses. The alarm tests the
initial command. This does not establish Turing universality.

## Replay

```sh
make orbit_fast
python3 -m research watch_head_lift --diagnostic
python3 -m research watch_head_lift_check
python3 -m unittest discover -s tests -p 'test_watch_head_lift.py'
```

The first six contacts after handoff have the following values.
Site P is where the control pair begins at tick T. At T+1 read
the two writes at physical sites P−1 and P in that order.
The offsets in the last column refer to the moving rays at T,
so offset −2 selects the left write and −1 selects the right write.

| T | P | Control pair | Before | Regular writes | Actual writes | Selection |
|---:|---:|---|---|---|---|---:|
| 118 | −29 | 00 | 00 | 01 | 00 | −1 |
| 142 | −35 | 01 | 00 | 00 | 01 | −1 |
| 165 | −42 | 10 | 00 | 01 | 11 | −2 |
| 191 | −46 | 01 | 00 | 11 | 01 | −2 |
| 212 | −55 | 00 | 00 | 01 | 00 | −1 |
| 236 | −61 | 01 | 00 | 00 | 01 | −1 |

In the third row Rule 30 writes one at site −43 at tick 166.
On a separate copy, restore just that bit to zero. The next contact
moves from tick 191 to tick 189 and selects the right write instead
of the left. The [infinite sensitivity theorem](../../../Rule30/WatchHeadLiftControl.lean)
guarantees repeated changes of timing. This particular change of
address is a finite replay. No claim about every address change
depends on that replay.

## The initial command and the carrier

At tick zero put the upper 74 bits of one [Fuse](../fuse/README.md)
tile on sites −57 through 16. The right exterior repeats the 240-cell
idle tile starting at 17. The left exterior repeats 15 bands of 30
cells. In the [encoder](watch_head_lift.py) a band is a packed
integer with its low bit at the left site.

In the frame moving right with the Rule 30 rays the update is

```text
H x(j) = x(j) XOR (x(j+1) OR x(j+2)).
```

At tick two the register on ray −15 holds B = (NOT U) OR D.
The command fires exactly if U AND B, equivalently U AND D.
Its first 95 ticks are checked directly. The initial signal entering
the first certified band at tick 95 consists of a 52-cell packet.
On any inactive command the entire moving row returns every 15
ticks, including the joint between the two different exteriors.

Number the cuts from i = 0. Cut i is ray −57−30i and its nominal
phase at tick t is (2−i+t) mod 15. For a pair of cells starting at
a cut, let A denote the first cell and Y the OR of the two. A
contact is the first departure of (A,Y) from that phase of the
undisturbed band. This is how the proof identifies the leading edge.
The physical alarm needs no phase calculation.

## Why the pulse cannot stop

The [inverse certificate](../../../Rule30/WatchHeadLift.lean) gives a general
local bound for the carrier, even allowing arbitrary higher cells.
If the 38-cell joint initially matches the two regular bands, an
incoming departure at time T forces the next departure between
T+15 and T+46. There are 60 accepted 37-cell windows. Leaving their
list enters one of 1,324 prefixes for which the lower boundary
cannot stay regular. The kernel checks all four choices of the next
two higher cells. An integer delay decreases until a contradiction
to the regular boundary is visible. The [transfer proof](../../../Rule30/WatchHeadLiftRail.lean)
uses the converse implication from regular lower output to earlier
regular upper input.

For the actual released pulse a sharper bound holds. Each new
contact arrives in **15 through 29 ticks**, so the physical position
moves left by at least one and at most fifteen sites. The proofs
track a variable number of known cells starting at the next cut.
While that cut is quiet, one Rule 30 step advances the known window.
An exit from the quiet phases moves the tracked cut 30 rays farther
left. At this instant the next 30-cell band is still on its ordinary
trajectory. It is joined onto the surviving part of the old window.
The more distant unread bands remain regular by the same boundary
law.

The [pulse certificate](../../../Rule30/WatchHeadLiftWave.lean) has 4,368
windows and 17,472 transitions. All bits outside the named window
are unrestricted. A strict age increase bounds quiet runs. Two
countdowns bound the wait for the two address choices by 70 and
125 ticks respectively. At contact exactly one of A and Y differs,
and the cell on ray j−1 is zero. The controls for rays j−2 and j−1
are therefore A and Y. The [write theorem](../../../Rule30/WatchHeadLiftWrite.lean)
follows directly from the ordinary update.

An additional [countdown](../../../Rule30/WatchHeadLiftControlCert.lean)
forces visits to 44 windows with a verified one-cell dependence.
For these, undoing the selected write on the diagnostic copy brings
the next contact at T+21 or T+24. The original stays regular at that
cut through this time and delivers its contact by T+29. Each of
these comparisons uses just the known packet and an ordinary
finite cone after the write.

Every fixed ray still has a finite temporal period. However, the
[periods of selected cells](../../../Rule30/WatchHeadLiftGrowth.lean)
are unbounded on this one orbit. Before each selected write the
target follows the regular 15-tick phases. If the actual ray had
a period p with 15p no larger than the time of the write, its new
value would agree with an earlier regular sample of that phase.
The selected write proves the opposite. This is a growth result
about raw histories. It gives no independent memory decoder.

## A stationary alarm

The [global test](../../../Rule30/WatchHeadLiftMarker.lean) looks for
`1100110` in increasing site order. All inactive inputs avoid it
at every site and time. For any nonnegative distance d, move the
patch and the two backgrounds right by 80+d. The [station](../../../Rule30/WatchHeadLiftStation.lean)
checks exactly sites 0 through 13 at every tick. It reports when
the word begins at any of the eight possible starts in that window.

Each pulse state certifies a lower bound on its physical position
relative to a station that has seen no report. If the next step
would violate the bound, a checked offset in the current packet
already contains the word within the station. Since the contacts
move indefinitely to the left, a positive run must report. Initially
the station is too far from the command to distinguish its inputs.
The [installer](../../../Rule30/WatchHeadLiftInstall.lean) proves that the
first report is strictly after d and strictly before 95+29(71+d).
This upper bound is used for finite replay. The observer itself
has no timer.

| d | Measured first report |
|---:|---:|
| 0 | 255 |
| 32 | 458 |
| 256 | 1,525 |
| 2,048 | 10,474 |

The native replay also checks 1,024 successive fresh records
through tick 25,681. A packed Python simulation proposes times.
The independent orbit runner rechecks the control pairs at every
intervening tick from the previous crossing and both physical
writes. A separate [table checker](watch_head_lift_check.py)
decodes the Lean literals. It is not used by the proof.

Import `Rule30.WatchHeadLiftControl` for all theorems. The main
results are `HeadLift.forever`, `HeadLift.recurring`,
`HeadLift.Tap.pair`, `HeadLift.control`, `HeadLift.growing`,
`HeadLift.global` and `HeadLift.late` under `Rule30`.
