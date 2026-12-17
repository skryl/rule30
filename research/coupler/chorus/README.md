# Repeated returns to one stationary column

On the [Current](../current/README.md) installation of any halting
two-counter computation, choose any finite number of packets.
**One stationary column receives them all.** Each packet makes a
separate westward trip from a new opportunity of the same genuine
low command. All these runs of packets, of every finite length,
already occur in the same unedited orbit for that input.

The column can be observed from tick zero. The first high on a
second column starts the test. Alternatively use just the receiver
with a countdown from its own first high. Both tests reject every
selected trial on nonhalting computations.

There are two important remaining quantifiers. Selecting a pair of
columns still uses the [Gate](../gate/README.md) command qualification,
trial date and geometry. Different finite lengths can use different
locations. The result does not give one fixed station for all trials
or an infinite sequence of certified packets at that station.

## Listen from boot

The raw table has a terminal high followed by a blank eastern
half-line. That high moves to the right by one site per tick.
It supplies an exact physical start event for a pair chosen as
follows. Let T be the first opportunity of the intended group
and m the number of Flare hops in the [first crossing](../../../Rule30/CouplerCurrentReach.lean).

* The [wake column](../../../Rule30/CouplerChorusEdge.lean) sits at the
  position reached by the terminal high at T. Its first high
  arms the receiver. These sites can be far apart.
* The [single-column test](../../../Rule30/CouplerChorusTimer.lean) uses
  the receiver's own first high. Wait exactly the raw table length
  plus 2 plus 13m ticks. This delay is common to all tapes and
  echoes at the selected rank. It grows without bound with rank.

Either way, apply Current's rule on the first eleven-tick clock
disagreement after arming. If accepted, subsequent 010s can be
counted at this very column. No further location or timing inputs
are needed. The count includes the first confirming 010. Extra
010s in the gaps between certified packets are permitted.

One [diagnostic change](../../../Rule30/CouplerChorusVeto.lean) of the head
tap at the original first opportunity preserves both first highs
and vetoes both tests at **every** later trial of the same command.
No such change occurs during computation.

## Why a moving source can return repeatedly

Write S for the physical period of the opportunities at a genuine
low command j. The first opportunity in a group is numbered n.
At opportunity n + 13q the sender is 13Sq sites farther east,
so a signal needs Sq extra hops to hit the original receiver.
The required extra restoration depth is at most 39Sq cells.

[Chorus](../../../Rule30/CouplerChorus.lean) uses the following sequence.

```
q₀ = 0
rᵢ = 79 + 39 S qᵢ
qᵢ₊₁ = qᵢ + 2^rᵢ
```

At the final requested opportunity, choose n to make the absolute
strobe age divisible by the required power of two. The offset
between successive opportunities is itself divisible by the
earlier required power. All earlier restorations therefore hold
as well. Arbitrarily late choices of n satisfy these congruences.

Relative to the first opportunity at T, packet i departs at
13Sqᵢ and arrives at 26m + 39Sqᵢ. Each arrival precedes the next
certified departure. [Line](../../../Rule30/CouplerChorusLine.lean) gives the
first 010 after each departure and a fresh interval of valid
arming times. [Result](../../../Rule30/CouplerChorusResult.lean) and
[Column](../../../Rule30/CouplerChorusColumn.lean) connect the two continuous
tests to the fixed compiler. A late opportunity can occur after
source exhaustion. It is an echo of one generated head.

## Why the first receiver still moves east

The Flare pin also launches a westward packet at the origin of
the master clock. Ahead of this packet the medium is exactly
periodic. [Limit](../../../Rule30/CouplerChorusLimit.lean) uses this untouched
region to show that the tap distance d at dyadic delay U satisfies
2d ≤ 370 + 3U. For the first receiver s above, [Drift](../../../Rule30/CouplerChorusDrift.lean)
then proves

```
2T ≤ 3s + 208.
```

Consequently a fixed s has a finite deadline for the **first**
opportunity used by this particular test. The bound leaves room
for later returns to that same station and other sender designs.

## Checks

```sh
lake build Rule30.CouplerChorusColumn
python3 -m unittest discover -s tests -p test_coupler_chorus.py
```

The [finite replay](coupler_chorus.py) checks translated landing cones,
rightmost-edge timing and small analogues of the return congruences.
Even two full-scale aligned opportunities can require enormous dates.
The shared orbit, full powers and arbitrary packet count are verified
in Lean.
