# A cyclic tag queue read by first returns

A fixed program and any finite binary tape compile into one finite
Rule 30 patch with zero tails. A moving observer consumes the head,
reads a program entry, finds the end when an append is needed, and
recognizes the return with the new symbols in place. It repeats from
that row. All observations are on **one unedited Rule 30 orbit**.

[Queue.marked](../../../Rule30/CompassQueueMarked.lean) proves

```
Halts next p.marked (initial p.prog w)
  ↔ ∃ t, announce p.prog.size (data p.prog).length p.mark.val
                  ((code p.prog).row w) t = true
```

for every [Plan.Target](../../../Rule30/Plan/Pass.lean) and input w. A marked
one is read before the step, even for an empty appendant. An empty
tape is silent. [Queue.exactTrial](../../../Rule30/CompassQueueTrial.lean)
separately handles ordinary CTS halting on the empty tape.

**The observer is external.** It follows moving coordinates,
restarts at its own events, and compares a band of unbounded width
with a past row. These theorems do not give a fixed pattern at an
absolute location or prove weak universality.

## What the observer uses

* Every P ticks, look at sites relative to the current time. Thus
  ray r at elapsed time t is physical site t+r. P is constant for
  a given header length d, namely 16 times two to the power
  max(1,d).
* The fixed moving sites 1 through d display a binary table after
  twice the header period minus one tick from each launch. This
  is earlier than the next strobe. The observer also uses this
  payload to compute the board's decreasing sequence of tap
  positions. The sequence is independent of the tape.
* A **clear band** above tap j has all zeros from the site just
  above that tap through site −3, then a one at −2. The head
  address j is found by the first one below −2. The cell at
  the tap must be one and the band must be clear.
* A clearance wait takes the first strictly later strobe with
  a clear band at the current address. The test uses the current
  row only, once the address is selected. A restore wait uses
  the same finite interval with a previously observed bit string
  as its target.
* The program phase is the head address divided by three, reduced
  modulo the number of entries. Both the phase and the calibrated
  tap positions are calculated by the observer. It counts a bounded
  number of extra clearances determined by a physical table entry.
  It supplies no rank-dependent wait times.

## Reading data and deciding emptiness

In increasing bit order each tape symbol b occupies the three bits
0,b,1. Write B for the resulting number. The stream index E at
head address j is

```
B([]) = 0
B(b :: w) = 4 + 2b + 8 B(w)
E(j,w) = 2^j (B(w)+1).
```

The complete moving row is the finite program header evolved
through P E + 1 ticks in the moving frame. At the initial launch
j is zero. [Band](../../../Rule30/CompassQueueBand.lean) proves that a
band at j has period exactly 2^j strobes from every phase. It
is clear at precisely the multiples of 2^j. The proof uses the
rightmost changed site when the stream index is incremented by
a power of two.

Wait for the first clearance at j. Read the cell on tap j+1.

| First cell | Additional wait | Second cell on tap j+2 | Result |
| --- | --- | --- | --- |
| 0 | None | Unused | Head 1 |
| 1 | First clearance at j+1 | 0 | Head 0 |
| 1 | First clearance at j+1 | 1 | Empty |

This [empty test](../../../Rule30/CompassQueuePop.lean) distinguishes an
empty tape from a tape of any positive number of zeros. On a
nonempty tape the final row is exactly the launch at j+3 for
the old tail.

## Appending and returning

A zero head needs no append. A one selects the current table entry.
For appendant v the entry is B(v)/2, written in binary at a common
width. A zero entry needs no further work. Otherwise let y be the
surviving tape's launch just observed.

1. Repeat the physical pop observations until the first empty
   test. Its starting address k gives the tape end. The search
   consumes the surviving symbols in the observed trace without
   changing any cell by hand.
2. Take the entry minus two additional clearances at k+1. The
   count is nonnegative for every nonempty appendant.
3. Wait for the first strictly later strobe whose band at k agrees
   with the corresponding band of y. This is the new launch.

To see why this works, let r be the stream index of y. Then
0 < r ≤ 2^k. The search finishes at index 4·2^k. The extra
clearances finish at B(v)·2^k. The first positive match is r
strobes later, even in the boundary case r = 2^k. The resulting
index is exactly E(j+3,tail ++ v). Every surviving symbol remains
at the same bit addresses. [Keep](../../../Rule30/CompassQueueKeep.lean)
also proves that the adjacent reflected Gray records remain
unchanged through the last surviving position.

[Event](../../../Rule30/CompassQueueEvent.lean) gives the exact unique
command outcome and duration. [State](../../../Rule30/CompassQueueState.lean)
proves that every nonempty transition restores the same relation
for the literal next CTS configuration. The Boolean trial checks
bound all searches by a proposed elapsed time. They use the
initial row, the time, the fixed table dimensions and, for the
marked convention, the fixed marked instruction. They require no
supplied phase, step count, list of returns or halting bound.

## Why a stationary alarm is still missing

The calculation compares observations at different times. The
survivor band can hold arbitrarily many bits. The interpreter
selects which observations count as launches, and only a head
reading at such a launch can report a marked instruction. An
internal end search can see emptiness even on a nonhalting input.

For a fixed table all compiled inputs are phases of a single
orbit in the moving frame. [Boundary](../../../Rule30/CompassQueueBoundary.lean)
proves that even an arbitrary predicate on the complete current
moving row, checked at every tick, cannot implement the
empty-tape test for the one-rule program appending 1. Input 1
runs forever, yet its moving trajectory includes the entire
future of input 00, which halts. This obstruction concerns the
moving row and this encoding. It makes no claim about detectors
at fixed absolute sites.

## Replay

```sh
lake build Rule30.CompassQueueMarked
python3 -m unittest discover -s tests -p 'test_compass_queue.py'
python3 -m research compass_queue --rules '1,0' --word 1 --steps 4
python3 -m research compass_queue --rules '0,' --word 10 --steps 4
python3 -m research compass_queue --rules 10 --word 1 --steps 1
```

The first run reads two different program entries. It consumes
each appended symbol on the next launch.

| Head | Phase | Clearance count in use | Last tick |
| --- | ---: | ---: | ---: |
| 1 | 0 | 3 | 12,544 |
| 1 | 1 | 2 | 80,128 |
| 0 | 0 | 0 | 129,280 |
| Empty | 1 | 0 | 522,496 |

The second run compares a nonblank survivor band and finishes
at tick 514,304. The third appends two symbols after removing
one. The Python observer checks every raw measurement against an
independent orbit replay. The three examples were also replayed
using the AVX-512 backend. The command bound limits the examples
only. The Lean invariant has no such bound.
