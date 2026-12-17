# Serial contacts on the same two columns

[Carry](../carry/README.md) joins a moving queue to one stationary
Flare and Vane receiver. Serial repeats this operation at unboundedly
many later commands on a single ordinary Rule 30 history. The selected
observation windows are exact. Two limitations matter for universality.

* There is no proof of silence in every transition between windows.
* Every finite stage has a periodic western exterior. The single row
  obtained as the limit **provably has no periodic western exterior**.

All preparation is on the initial row. A changed cell at a later time
appears only in the separate causal check.

## Construction

Start with a loaded, pace-32 clock and a source whose queue is always
nonempty. Choose a source index function with `goal i ≥ i`. At each stage
take an index large enough that its moving address lies strictly west
of all previously protected detector cones. Compute its actual reading
on the current deck and retain the residue modulo `4·8^k`. A congruence
modulo 143 places one later copy at the receiver.

For address intercept `a` and retry number `u`, the opening time is
`s = 32u`. Choose `H ≥ 1` with `437 + 143H = a + s + 1`. Invert the
desired western panel at time `s` back to time zero. No initial cell at
or east of `a` changes. This preserves every older address trajectory,
its physical intercept and the selected residue, even when a later
installation changes the history of deeper masks.

The actual signal is the moving cell at `(s+1, 437+143H)`. The same
stationary sites 281 and −884 test every contact. At relative start
times through `deadline H − 11`, a match occurs exactly at that last
time and exactly for a high source head. Flipping just that moving
cell in a diagnostic run complements the scheduled Vane test.

The initializer does substantial finite computation for **each**
installation. It chooses the commands and retry dates externally.
The one infinite row has an effective cellwise definition. Cell `j`
is final after at most `max(0,−j)` installations. This construction
supplies no finite periodic encoding for the infinite receiver.

## Why the limit cannot have a periodic west

At one stage the Vane latch repeats its whole negative half at times
spaced by 1,048,576 ticks forever. A later reset demands 2,097,152
consecutive ticks of undisturbed Flare across sites −143 through −1.
Those two requirements conflict. Pick a pair of consecutive Vane
returns in the reset interval. Across the 143 sites choose the first
phase to be 1. The second phase is 40, and these Flare bits differ.
Thus consecutive finite-stage rows always differ.

There is a separate reason this precludes a periodic limit. At transfer
time `d` each new finite stage has western preperiod plus period bounded
by `B = 2^(2(d + 1 + 1034844 + 2097152))`. The next installation
protects at least the last `B+B²` negative cells and all cells east of
them. If the limit had fixed preperiod and period, eventually both
descriptions would fit this bound. Agreement on that strip then gives
agreement everywhere by stepping both periodic tails by the product of
their periods. The finite stages would eventually be identical,
contradicting the forced reset. This obstruction concerns this spacing
and preparation.

## Lean

* [Mount](../../../Rule30/QueueVetoSerialMount.lean), [Date](../../../Rule30/QueueVetoSerialDate.lean)
  and [Signal](../../../Rule30/QueueVetoSerialSignal.lean) prove retry alignment,
  inversion, exact detector windows and the diagnostic.
* [Deck](../../../Rule30/QueueVetoSerialDeck.lean), [Step](../../../Rule30/QueueVetoSerialStep.lean)
  and [Phase](../../../Rule30/QueueVetoSerialPhase.lean) transfer taps, masks and
  retries to the next clock.
* [Tower](../../../Rule30/QueueVetoSerialTower.lean) and
  [Limit](../../../Rule30/QueueVetoSerialLimit.lean) construct every finite
  stage and the common limiting row.
* [West](../../../Rule30/QueueVetoSerialWest.lean) and
  [Clash](../../../Rule30/QueueVetoSerialClash.lean) prove the obstruction.
