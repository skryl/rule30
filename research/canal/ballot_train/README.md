# Two generated queue decisions arrive at fixed sites

The [Ballot gate](../ballot_gate/README.md) sends the cyclic-tag tapes for
commands 8 and 9 to **fixed sites +50 and +44**, even after arbitrarily
many relays. A single intervention at either site reverses the final
outcome. An intervention at +50 also changes what physically arrives
at +44 twenty-three ticks later.

Use the program **(0, 1, 01)** on **pq1**. Choose any integer n ≥ 1,
set d = 533n and start on the ordinary two-sided phase-11 Canal field.
Set d+52 to 1−p and d+54 to q. The 101 input is the undisturbed field.
The positive 111 input changes just one cell.

Let L = 1677n. The transient tapes for commands 0 through 7 appear
at ticks 0 through 7 near d, exactly as in the Ballot gate. After that,
every display and the alarm are stationary at the receiver.

| Command | Tick | Physical display | 111 | 001, 101, 011 |
|---|---|---|---|---|
| 8 | L+63 | Include +49 if +50 is high, then +47 | 01 | 1 |
| 9 | L+86 | Include +43 if +44 is low, then +40 | 1 | 01 |
| 10 | L+228 | Site −2 | 0 | 1 |
| 11 | L+229 | Empty if −3 is high, otherwise the bit at −7 | ε | 1 |

The last three views continue as in the Ballot gate on the negative
runs. An observer watching **every tick at −3** sees the first
**1001** exactly when the positive tape empties. The word never occurs
on the continuing histories. The observer does not need n or L.

## A longer travelling word

At tick 479, read the 72 sites starting just east of d−82, low site
first. On the positive history they hold

```
0x5d966f26a341940adb
```

Every 129 ticks this *entire* word reappears 41 sites west. The
sixteen low bits alone are the familiar Canal packet. The extra
bits control the two displays ahead of it.

Here is a local statement independent of the initial board. Suppose
a station b has phase 11 on its western half and the 72-bit word
to the east. Run 129 ticks. Throughout this crossing fresh arbitrary
changes are allowed beyond b+72. With j = b−82 the following events
are forced.

| Tick | Observation |
|---|---|
| 100 | Phase 9 at j, sites j+1 through j+126 fixed, site j+50 high |
| 123 | Phase 6 at j, sites j+1 through j+113 fixed, site j+44 high |
| 129 | Same 72-bit word at b−41, with phase 11 |

These properties iterate with the eastern boundary moving west.
Taking the crossing with b = 82 gives the stationary displays above.

## One edit on a comparison trajectory

Keep the ordinary history up to the indicated display. Flip the
occupancy bit there and apply ordinary Rule 30 from then on.

* Flipping +50 at L+63 removes or inserts the leading zero in tape 8.
  The new tape 9 appears at L+86.
* Alternatively flip +44 at L+86. Tape 8 is untouched and tape 9
  acquires or loses its leading zero.

Either edit on 111 produces the continuing suffix, with no future 01
at the receiver or any western station. After 284 ticks from the
first edit or 196 from the second, the receiver reaches the same
phase-7 lock with eleven-bit prefix `0x1a7`. Either edit on *any* of
the three continuing histories forces the terminal suffix and its
first 1001 at L+229. The twelve histories share the same display
schedule.

These are separate interventions. At n = 1 on 111, flipping both sites
restores +44 to high but the receiver reads 00 at L+221, where the
ordinary run gives 01. The [test](../../../tests/python/canal/test_canal_ballot_train.py)
checks this limitation on a finite light cone.

## Scope and verification

The positive ordinary report is generated in one trajectory with
no intervention. Distance varies the flight time. The source still
has only four inputs and bounded queue length. Producing the two
stationary decisions at an unknown time selected by an unbounded
source computation remains open.

```sh
python3 -m research canal_ballot_train 11 --distance 6
python3 -m research canal_ballot_train 11 --distance 6 --switches 10
python3 -m research canal_ballot_train 01 --distance 6 --switches 01
python3 -m unittest discover -s tests -p test_canal_ballot_train.py -v
lake build Rule30.CanalBallotTrainTag
```

The [replay](canal_ballot_train.py) checks finite prefixes. At
distance 6 the ordinary positive run exhibits 77 copies of the
72-bit word up to and including the receiver, and empties at 10291.

* [Seed](../../../Rule30/CanalBallotTrainSeed.lean) verifies launch.
  [Facts](../../../Rule30/CanalBallotTrainFacts.lean) and
  [Path](../../../Rule30/CanalBallotTrainPath.lean) prove the recurrence and
  both physical readings using [finite projections](../ballot_screen/README.md).
* [Veto](../../../Rule30/CanalBallotTrainVeto.lean) proves the two lock
  certificates and the changed ninth tape.
  [Window](../../../Rule30/CanalBallotTrainWindow.lean) covers all twelve cases.
* [Clock](../../../Rule30/CanalBallotTrainClock.lean) proves the first alarm
  from initialization. [Tag](../../../Rule30/CanalBallotTrainTag.lean) proves
  the displays for every command, including all continuing histories.
