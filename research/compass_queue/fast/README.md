# A shorter strobe for the cyclic tag Queue

The [Queue](../overview/README.md) needs a clock long enough to recover
its stored table. The calibrated moving reader below can use any
positive period of the header in the moving frame. It leaves the
ordinary Rule 30 orbit unchanged.

For the two-entry program appending 1 then 0, the six-bit header
packs as 55, lowest ray first. It returns in **four ticks**. The
original Queue uses 256 ticks per strobe. On input 1 the next tape
contains a generated one at address 3 after 49 strobes, now **196
ticks**. Marking phase 1 makes this the first mark. The program
appending 1 at both phases uses header 63 and period eight.

## Requirements on an installation

Let H be Rule 30 in the moving frame. Put the header at ray d,
with the right exterior blank. The initial row x is already at
launch age E. A clock supplies two checks.

* At the chosen strobe P, every ray at or above d has the same
  value in H^P x and x.
* At every dyadic offset P·2^j, some explicitly bounded ray at or
  below d changes. The highest changed ray is tap j. A search from
  d down to the witness finds it in finitely many observations.

With a period-143 [Flare](../flare/README.md) left exterior
the second requirement follows for any power-of-two P. Other
installations can supply their own witnesses.

At each strobe, wait P−1 ordinary ticks from its start and read
rays d+1 through d+D. These D bits must initially equal the stored
table. The upper ray condition makes this true at every strobe.
In particular, placing the requested header one tick into its
period restores the table at this reading.

## What the moving reader verifies

The band strictly above tap j through d has exact period 2^j
strobes. Its current contents identify the low j bits of the
absolute age E+n. The reference for a candidate age a is the row
after a+2^j(E+1)−E strobes from installation. Only the finite
comparison band of this row is needed.

Test a candidate head j and finite word w at age
2^j·(body(w)+1). Compare at precision j+3·length(w)+3. The final
three bits include the first empty record. At every valid command
this test accepts exactly one address and tape. Read the current
table entry and compute the Queue duration from the decoded word.
After that many strobes the physical row passes the corresponding
test for the next configuration. Empty tapes make no move. A mark
checks the phase and a one at the head before the step.

This is an external reader with potentially unbounded comparisons
and computed waiting times. A physical alarm must run independently
on ordinary ticks. The calibration age E can also carry input
information if two proposed inputs give the same physical row.
A detector claim therefore requires separate proofs about the
actual installed rows.

## Kernel proofs

All results are under Rule30.Rotor.Front.Pair.Compass.Queue.Fast.

| Module | Results |
| --- | --- |
| [Clock](../../../Rule30/CompassQueueFast.lean) | Finite suffix certificates, persistent header, tap calibration |
| [Band](../../../Rule30/CompassQueueFastBand.lean) | Exact band periods and age comparisons |
| [Tape](../../../Rule30/CompassQueueFastTape.lean) | Unique finite tape test and the highest differing bit for a changed head |
| [Run](../../../Rule30/CompassQueueFastRun.lean) | Exact command durations, transition invariant and marked observer for every enabled table |

Run `lake build Rule30.CompassQueueFastRun`.
