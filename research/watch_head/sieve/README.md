# A fixed word rejects two false contacts

Use the [Sentry](../sentry/README.md) copy program and its unchanged
66-site installation. Read **111100010111010101001000000 at sites 7
through 33** in increasing site order on every ordinary Rule 30 tick.
The first report on input 1 is at tick **24,676**. On input 0 the word
stays absent forever. Neither a timer nor an observation controls the row.

| Event | Tape 0 | Tape 1 |
| --- | --- | --- |
| First 0110 at sites 25–28 | 22,159 | 17,239 |
| Restoration of both receivers before the first 10100 | None | 17,260 |
| First 0110 after that restoration | — | 24,659 |
| First 10100 at sites 22–26 | 22,176 | 24,676 |
| Sites 27–33 at that contact | 1000001 | 1000000 |
| First full word at sites 7–33 | Never | 24,676 |
| Entry into a closed silent set | 22,630 | — |

At their respective first 10100 contacts the two rows agree at **every
site strictly left of 33**. Site 33 decides this test. Even this
distinction would give only a single negative observation. The proof
checks every remaining tick on tape 0 until the row enters the closed
set. From then on, the first seven sites of the proposed word can
never match.

The generated cell on the tape 1 branch controls this detector too.
Changing just site 3,180 at tick 3,136 makes the detector permanently
silent. In separate comparisons, setting just site 29 at tick 17,233
makes the detector report exactly when that site is set high, for
either history. These are diagnostic runs. Neither ordinary trajectory
uses an intervention.

## What recurs

Take the positive-site word in increasing order, lowest bit first.
At the start of a round sites 1–26 hold 0x2bf1de4. Call the upper word
beginning at site 27 z. The bit at index z mod 32 of 0xe6d7e457 must
be one. Higher bits are unrestricted. While the receiver waits, z
updates by ordinary Rule 30 with left inputs from 0xf771f, low bit
first, for twenty ticks.

* If site 27 is low at tick 15, neither detector fires in the round.
  The same 26-site controller and five-bit constraint return at tick 20.
* If site 27 is high, the first 10100 occurs at tick 16. The full word
  then matches exactly when the bottom seven bits of the updated z
  represent one.

The short detector has an exact first-contact theorem for arbitrary
valid z. The longer word refines that contact. A rejected 10100 may
leave the controller, so a general guarantee about later ticks needs
an additional invariant. In this example the 13-site closed set gives
that guarantee.

The original 28-site Sentry receiver fits in the lower one with
z = 2 + 4y, where y starts at site 29. Every valid Sentry round
finishes without 10100, even on its 0110 branch. The following three
classes of y all give 0110 at tick 19. These checks allow arbitrary
higher bits on every class.

| Low bits of y | What happens next |
| --- | --- |
| 29 bits, 0x6b456d9 | Both receivers recover at tick 40 with no 10100. |
| 24 bits, 0xfb16d9 | The first 10100 at tick 36 qualifies. |
| 19 bits, 0x19fd9 | The first 10100 at tick 36 fails at site 33. |

The tape 1 trajectory enters the first class after 861 rounds and the
second class 369 rounds after restoration. The tape 0 trajectory
enters the third class after 1,107 rounds. These counts certify the
trajectories and do not appear in the installation.

**Scope.** This proves exact recognition on the two original one-bit
copy tapes, where the initial one is already marked. The guard and
spacer came from finite searches. There is no general proof that a
generated first mark at an unknown depth selects the qualifying
class or that unrelated branches always stay silent.

## Checks

Run the finite replay and tests from the repository root.

```sh
make orbit_fast
python3 -m research watch_head_sieve --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_sieve.py -v
lake build Rule30.WatchHeadSieveEdit
```

The replay compares the upper recurrence with a full Rule 30 light
cone on every tick up to the first 10100. Its finite horizon does
not certify infinite silence. The kernel proofs are in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve`.

| Proof | Lean modules |
| --- | --- |
| Lower invariant, physical trip and recurring update | [Table](../../../Rule30/WatchHeadSieveTable.lean), [Lift](../../../Rule30/WatchHeadSieveLift.lean), [Cycle](../../../Rule30/WatchHeadSieveCycle.lean) |
| Literal word and permanent exclusion | [Guard](../../../Rule30/WatchHeadSieveGuard.lean), [Safe](../../../Rule30/WatchHeadSieveSafe.lean) |
| Connection to 0110 and the three prefix classes | [Bridge](../../../Rule30/WatchHeadSieveBridge.lean), [Cases](../../../Rule30/WatchHeadSieveCases.lean) |
| Exact ordinary trajectories and single-cell comparisons | [Rejection](../../../Rule30/WatchHeadSieveRejection.lean), [Trial](../../../Rule30/WatchHeadSieveTrial.lean), [Edit](../../../Rule30/WatchHeadSieveEdit.lean) |
