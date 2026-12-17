# Eleven ticks at one site detect the moving Queue report

On the [moving Queue bridge](../bridge/README.md) either of two
small tests detects every accepted retry, with no false positives.
Check all ordinary start times from initialization.

| Test | Location | Read in increasing order |
|---|---|---|
| One fixed column | Site −948 at ticks t through t+10 | `10100000101` |
| One fixed row | Sites −958 through −945 at tick t | `01110101011111` |

The tests have the same start times. The spatial test is immediate.
The column test needs ten further ticks. **Eleven consecutive samples
are optimal at this column** for recognizing reports on the moving
bridge. Every ten-sample window of the reporting run occurs somewhere
on its quiet companion, at each input size. This lower bound applies
to any test of a single ten-bit window. It places no restriction on
readers with extra state, other columns or spatial tests.

## What the signal means

The two Fuse inputs of each size share command number K, read date T
and travel length m. At the scheduled contact, the physical symbol
v on the moving rank starts a repeating transmitter. On the active
arm an actual packet reaches the station while the receiver is busy.
A second copy reaches the same station after the first receipt has
changed the receiver to ready. This repeats every two visits.

* For v = 0 the small words occur exactly at
  **T + 10m + 14,993 + 26,734k**, for every k ≥ 0.
* For v = 1 they are absent forever.

Thus both tests detect cyclic tag exhaustion and the generated 0110
condition on these two families. On the [eight-input retry circuit](../retry/README.md)
the formula uses T = m = 0 and v is the actual Rule 110 result at tick
14. The small words occur 482 ticks after the earlier long alarm.

The circuit still has one prepared source contact. Later transmissions
retry the stored decision. The proof does not supply arbitrary
unreserved Queue reads or general universality.

## How the all-time proof works

At an ordinary launch the sensor follows a period-101 reference.
An accepted receipt removes one high at offset 486. The short word
starts four ticks before that missing high. The long approach has its
own period-14 field. A direct check excludes the word from both
periodic regions.

The remaining samples include a change of direction, several moving
gates and passage through the receiver. Their values are certified
by checking the physical strips in reverse order. Each command
preserves a western continuation independently of the data it acts
on. A proved pair of edge cells handles the intermediate sixteen-tick
socket. Backwards verification uses left permutivity. Execution
itself uses forward Rule 30 only.

| Certificate | What it establishes |
|---|---|
| [Data](../../../Rule30/MovingReelShortData.lean), [Scan](../../../Rule30/MovingReelShortScan.lean), [Plan](../../../Rule30/MovingReelShortPlan.lean), [Check](../../../Rule30/MovingReelShortCheck.lean) | Boundary words, scan checker and finite checks |
| [Socket](../../../Rule30/MovingReelShortSocket.lean), [Transit](../../../Rule30/MovingReelShortTransit.lean), [Trace](../../../Rule30/MovingReelShortTrace.lean) | The actual traces, including all crossings between regions |
| [Window](../../../Rule30/MovingReelShortWindow.lean), [Timing](../../../Rule30/MovingReelShortTiming.lean) | Exclusion of all other start times |
| [Stamp](../../../Rule30/MovingReelShortStamp.lean), [Result](../../../Rule30/MovingReelShortResult.lean) | All 128 eastern extensions of the spatial word force the temporal word. Every acceptance writes the spatial word. |
| [Copies](../../../Rule30/MovingReelShortCopies.lean), [Minimum](../../../Rule30/MovingReelShortMinimum.lean) | Lower bound for any predicate of ten consecutive samples |

Nine of the ten windows containing the changed bit can be reproduced
during a normal return. The remaining window `1101010000` occurs
during approach to the first launch. Testing every tick makes this
last coincidence essential.

## Independent checks

```sh
lake build Rule30.MovingReelShortMinimum
make orbit_fast preload_fast
python3 -m research moving_reel_short
python3 -m unittest discover -s tests -p 'test_moving_reel_short.py'
```

[The replay](moving_reel_short.py) reconstructs the numerical
witnesses from ordinary evolution. It checks both alarms at all
starts over four visits. In AVX-512 replay the local active circuit
reported at 14,993 and 41,727. With shortened rank-1 and rank-2
approaches of 708 hops and T = 128, each active run reported at
22,201 and 48,935. All three companion runs were quiet. Full-size
Fuse times and infinite silence are Lean results.
