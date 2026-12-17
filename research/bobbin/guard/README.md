# Off-schedule computations on the five-phase Rule 30 queue

The [returned-X receiver](../board/README.md) runs a moving binary
queue and a stationary detector on one unedited Rule 30 orbit.
The queue reader starts at the installed epoch and follows the
unique duration returned by each move. What happens if a detector
looks for valid launches during those waits?

**One physical wait can contain a complete second computation.**
On the fixed mismatching input `(1,0)`, the authentic queue grows
and the stationary 01 at sites 0 and 1 stays absent. For every N,
some genuine Y write after command N has the following properties.

* Every binary tape of length at most N, in every one of the five
  phases, has a uniquely accepted parse strictly inside that wait.
* From each phase-zero launch, the **same clock and queue reader**
  recover the entire competing trajectory. It can extend beyond
  the wait. It has no further move exactly when its tape empties.
* The wait can be chosen to contain **all** 5N+17 moves of a
  competing trajectory with three writes, ending in an accepted
  empty tape with no further move. Three is the maximum number of
  writes on a phase-zero trajectory completed in these Y waits.

The result holds for every mismatching input of the returned-X
family. It rules out accepting a terminal solely because some
arbitrarily long finite chain of locally valid moves reaches it.
An authenticating schedule, an extra physical signal, or a
restriction on accepted histories could distinguish these cases.
The existing physical detector remains correct on its installed
inputs. The unrestricted five-rule halting problem remains open.

## Finding the second computation

For rank j and tape w, let B(w) be its bijective binary value,
with the first cell least significant and digits one and two.
The absolute launch age measured in 65,536-tick strobes is

    A(j,w) = 2^j (2B(w) + 5).

If L is the tape length, then

    2^(j+L+1) < A(j,w) ≤ 5 · 2^(j+L).

A wait during which tape length grows by at least three therefore
contains the launch of every v of length at most L at rank
j+L+2−|v|. This [general bound](../../../Rule30/BobbinGuardBand.lean)
works for any loaded Binary clock. In the five-rule application,
when j+L has residue four, it gives phase zero for each
[compiled input](../../forward_loom_bobbin/fifo/README.md) of length 5m+1.

To get **all phases without compilation**, consider the first
high in a late sweep numbered 5+3r with r positive. In this
[growing family](../../../Rule30/BobbinGuardGrowth.lean) the first high
has phase one and writes Y = `00100`. The last high and the next
write position both have residue four. Thus at least four zeros
follow that last high. The [binary weight](../../../Rule30/BobbinGuardRatio.lean)
satisfies 16(B+2) ≤ 17 · 2^L. Combining it with B(Y) = 35 shows
the next age is strictly more than 32 times the present age.

Take any v of length at most L−6. Begin at the first rank at
least j with the required phase. Its age lies below the wait.
Each additional five ranks multiplies the age by 32. The first
crossing therefore lands strictly inside the wait. The
[span proof](../../../Rule30/BobbinGuardSpan.lean) also checks the
parser's host-dependent length bound.

At such a launch of phase zero and rank k, every later live
command i on the competing trajectory has its unique tape wᵢ at
absolute age 2^k · A(i,wᵢ). The alternate times follow directly
from the same table and move lengths. There is no reset or change
to the installed epoch. See the [walk](../../../Rule30/BobbinGuardWalk.lean),
[scaling](../../../Rule30/BobbinGuardScale.lean) and
[physical samples](../../../Rule30/BobbinGuardPhysical.lean).

## The sharp finite trajectory

Use the competing input

    0^(5N) 00010000100001

of length M = 5N+14. Its three highs all have phase three.
Each writes one zero. After M commands exactly `000` remains.
Start at rank k = j+L−M, a multiple of five. The final high
places its starting age above the real start. Its terminal
age is 5 · 2^(j+L+3), still below the next genuine launch.
The [construction](../../../Rule30/BobbinGuardThree.lean) and
[fixed installation](../../../Rule30/BobbinGuardResult.lean) certify
each intermediate physical sample.

For example, N = 3 uses command 1901 on the fixed input.
The host tape has 98 cells. Inside the corresponding Y wait
the second trajectory starts at rank 1970 and reaches empty at
2002. These are ranks of the competing parse. The true queue
is still waiting for command 1902.

For the [upper bound](../../../Rule30/BobbinGuardLimit.lean), the end
of the Y wait is below 5 · 2^(j+L+4). An entire alternate run
starting at rank k with M cells and ending after t commands
must satisfy k+t ≤ j+L+3 and j+L ≤ k+M+1. The two-wave
production bound then allows at most four cells of new work,
ruling out all five-cell writes. If four single-cell writes
remained, the spacing of the corresponding highs at residue
three would lower the starting age too far. This leaves at
most three writes.

## How much of the moving row can be trusted?

The [echo calculation](../../../Rule30/BobbinGuardEcho.lean) concerns
any Fast clock and the entire moving half-line beginning at tap r,
including the tap. Two strobe times have identical movies there,
at **every ordinary tick** after the respective starts, exactly
when they agree modulo 2^(r+1). This also gives identical
prehistory as far back as both movies exist. Coordinates are
relative to the moving frame. A fixed laboratory sensor samples
different moving coordinates as time advances.

At a binary launch with rank j and tape w, taking r = j+h
there are exactly

    floor((B(w) + 2) / 2^h)

earlier copies. [Excluding them all](../../../Rule30/BobbinGuardCount.lean)
takes h = L+1, or L+2 for all-high tapes including empty.
At h ≥ 1, a nonempty tape matches the entire movie of empty
at the same rank exactly when it
[begins with a one followed by h−1 zeros](../../../Rule30/BobbinGuardEmpty.lean).

On a positive returned-X installation the tested pin is at h = 1.
At least 2^(L−1) such copies occur after the actual queue launch
and before the selected X command. None is a genuine command.
This is compatible with the stationary receiver, which relies on
a deliberately timed western structure.

There is also a constraint on repeating the same preparation.
Fix an eastern endpoint, a bit pattern on the strip from the
rank tap up to that endpoint, and a delay. At most one rank
can present the prescribed strip at an odd multiple of its
dyadic strobe. The initial delayed row has to disagree with
the pattern precisely at its rightmost mismatch below the
endpoint. The [test](../../../Rule30/BobbinGuardScan.lean) needs only
that initial strip. Thus N fixed preparations serve at most
N distinct ranks. The [actual board](../../../Rule30/BobbinGuardBoard.lean)
realizes its zero strip exactly at its selected rank.

Even for variable endpoints, seven consecutive blank sites
immediately east of the tap put a finite bound on the rank
at fixed delay. Every seven-site interval of the intact
[period-533 Canal](../../../Rule30/BobbinGuardCanal.lean) contains a high
at every time. Six consecutive blank sites do occur.
This argument concerns these specific preparations and leaves
other receiver geometries open.

## Checks

    python -m research bobbin_guard 3
    python -m unittest tests.python.bobbin.test_bobbin_guard

The script replays the source, inverts symbolic launch times
and checks individual move costs. The tests also evolve small
moving Rule 30 half-lines and check all phases of the Canal.
The Lean root `Rule30.BobbinGuardResult` proves the physical
claims at unbounded sizes.
