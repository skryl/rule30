# Rule 30 selects the first active Track sweep

A fixed receiver starts from a **false-half register** u of the
[eight-phase Track program](../../double_relay_bobbin_track/overview/README.md), before the
unknown number of even-length halvings. Every such halving takes 143
ticks and restores **the entire initial row for the new register**.
The receiver then tests one bit of the first true-half sweep. On a live
controller pass a generated marker suppresses every later challenge,
including at least one real incoming low pulse. A stop pass produces
the first `0011` at sites −2 through 1.

This simulates a projection of the halvings. It retains the data needed
for this contact. Other register cells and generation of the next
controller word are still missing. The proof uses a separate installation
for each supplied false-half state.

## Independent input slots

Choose a site r in the first true-half word. For each binary digit i of
the length of u, starting at zero, use a fixed code.

| Length digit | Bit of u at index 2^(i+1) · r | Physical slot |
|---|---|---|
| 0 | Either | Blank |
| 1 | 1 | Cold write |
| 1 | 0 or absent | Active-low test |

The [encoder](../../../Rule30/MovingReelBallotRank.lean) makes this choice for
every digit independently. It uses no valuation, selected rank or
pass outcome. With D digits, changes to the same 143-periodic
background are confined to [−40−4576D, −40].
The terminal digit is treated by the same rule as every other one.

At slot i, site 9 holds the previous marker at tick 143i. At tick
143i + 132, site 5 indicates a candidate, with site 3 carrying its
value. An even register length supplies a blank and preserves the
whole encoding of the halved tape after one slot. The
[turn invariant](../../../Rule30/MovingReelBallotTurns.lean) holds over
arbitrarily many such sweeps.

Let h be the index of the first set digit for a nonempty input.
If its candidate is low, the first stationary report occurs at
**143h + 163**. If high, the write sets a persistent marker.
Each subsequent low pulse restores the marker and every remaining
input. All ticks from zero onward are quiet. For positive r a high
winner always has a later challenge. The highest length digit requests
an index outside the tape. The [loss proof](../../../Rule30/MovingReelBallotLoss.lean)
identifies the entire western field with a challenge that reports at
163 on the empty receiver. The actual marked receiver stays quiet.

## Compiler connection

Use r = 2·(16B+1)+1 for compiler scale B. The
[contact proof](../../../Rule30/MovingReelBallotSource.lean) identifies site 3
with the real [phase-five command](../../coupler/beacon/README.md) of the first
true-half sweep. It is high on live controller passes and low on the
halt pass. [Ballot.fixed](../../../Rule30/MovingReelBallotOrbit.lean) proves
a two-counter program halts iff **some** supplied false-half register of
the fixed compilation reports. Every supplied false-half register
on a nonhalting run, including intermediate halvings, stays quiet.

The physical station handles rank selection and suppression of later
tests within one launch. It still needs a sender for the next packed
word on the same orbit.

## Replay

```sh
lake build Rule30.MovingReelBallotOrbit
python3 -m research moving_reel_ballot ...1.01.0 --full
python3 -m research moving_reel_ballot ...0.01.0 --full
python3 -m research moving_reel_ballot 00000000100000000000 --site 1
python3 -m unittest discover -s tests -p test_moving_reel_ballot.py
```

The first two examples use literal slots. The first remains quiet and
the second reports at tick 592. The third loads a binary register.
Replay lists triples of marker, candidate and value. The tests also
include finite single-site interventions, separate from the autonomous
runs. Infinite silence follows from the [marker invariant](../../../Rule30/MovingReelBallotLine.lean).
