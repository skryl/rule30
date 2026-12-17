# A fixed terminal after an arbitrary number of real reports

Choose a two-counter program and state and any finite number n.
One Rule 30 row now contains all of the following.

* A complete moving computation of the five-rule [Pulse](../../penta/twin/README.md)
  source, with a reader that still uses unbounded external arithmetic.
* At least n earlier [Serial](../serial/README.md) contacts. Each
  reaches the same two internal columns during its own certified
  observation window.
* A later live moving head with an independent, more westerly
  terminal. At **site 2**, watch for **two consecutive zeros** at
  any time, starting at tick zero. This reports exactly the chosen
  later head. A single edit of that head reverses the verdict in a
  separate diagnostic.
* The same period-143 western background and all-zero eastern
  background across all programs, states and finite n.

The site-2 terminal is silent forever on every nonterminating program.
Every terminating program fires on all sufficiently large installations.
**There is no computable choice of a sufficient n supplied by this
construction.** A termination later than the chosen report can be
missed. The proof does not give a universal Rule 30 detector.

## Two distinct kinds of observation

The internal receiver is the same pair of physical columns throughout
the n earlier stages. The moving head, Vane receipt and single-site
diagnostic are verified separately on the final patch for each stage.
The internal columns may have additional matches between windows.

The site-2 terminal is protected through all those windows and gaps.
Its own negative branch never loses its 11-tick rhythm. The positive
branch loses a high at the exact predicted deadline. The alarm can
simply look for the local pair. No timer, input length, source
interpreter or intervention is needed to inspect site 2.

The source keeps reporting a halt once it has occurred. Thus every
authentic earlier positive also guarantees a terminal positive.
This implication uses the source invariant. The terminal receives
a further physical read of the queue. It does not aggregate the
earlier stationary outputs through physical wires.

## Placement and proof

After the earlier stages, select a fresh address strictly west of
all the earlier detector cones in coordinates moving at speed +1.
Pick a genuine later retry T with T congruent to 1 modulo 26.
Translate the whole calculation so this bit meets the
[Pin](../../flare/pin/README.md) at site `15 + 143(T + 1) − floor(T/2)`.
The period-143 field now extends over all sites below 13 at tick
zero. Its phase in moving coordinates excludes every dyadic period
for the entire row, while the top moving rays keep their period.
This supplies a complete moving clock after the final operation.
The installer computes the physical tap positions, source visits,
masked dates, retry and translations before tick zero.

* [Clock](../../../Rule30/QueueVetoSerialClock.lean) proves genuine earlier
  receipts and constructs the full moving clock on the nonperiodic
  limit described in Serial.
* [Terminal](../../../Rule30/QueueVetoSerialTerminal.lean) and
  [Port](../../../Rule30/QueueVetoSerialPort.lean) establish the final
  detector, the full clock, and the selected read on the new row.
* [Finite](../../../Rule30/QueueVetoSerialFinite.lean) retains every earlier
  window under translation.
* [Universal](../../../Rule30/QueueVetoSerialUniversal.lean) and
  [Result](../../../Rule30/QueueVetoSerialResult.lean) prove the fixed
  backgrounds, the unbounded moving simulation, the all-time
  negative verdict and the cofinal family statement.

```sh
lake build Rule30.QueueVetoSerialResult
```
