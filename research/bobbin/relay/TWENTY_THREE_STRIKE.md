# One moving reader and an unbounded succession of physical writes

On the [period-23 array](TWENTY_THREE_WATCH.md), one initial
[clock change](TWENTY_THREE_RESET.md) reaches every stored bit in
order. A **single passive head** recovers each input digit as the
change arrives. Every primary operand eventually receives a different
write from its untriggered counterpart. The first exceptional writes
reach arbitrarily deep memory even while any chosen finite prefix of
the circuit repeats exactly.

These are statements about ordinary Rule 30 trajectories. The head
reads them without changing any cells. It makes one pass. Reusing its
output to control an unbounded computation within Rule 30 is open.

## Read the next digit

Data start on the west, one 372-cell tile per bit, least index
first from the east. Tile i holds its primary bit X at site
−5−372i. During the run its assigned site is z = t−5−372i.
The two tile words differ in several cells. For finite data the unused
west is the same period-372 zero tile. The east is period 299.
Start with the 1,281-cell clock converter at 214+299k, with k ≥ 0.

| Head mode | Action at every tick |
|---|---|
| Track, starting at −5 | Inspect z−9 through z+2. If quiet, move east one site. |
| First contact | Report the digit and start moving west. |
| Crossing | Move west for 186 ticks total, including the first move. Then resume tracking. |

While tracking, the bits at offsets 0, −1, −2, −3, −5, −7, −8
and −9 distinguish all 46 states of an intact operand. The label
gives a rotating digit and the phase within a 23-tick cycle.
Complement the digit when t modulo 46 is at least 23. This small
clock is needed only to decode the original bit.

Let R and Q be the cells one and two places east of X.
The arrival test compares the pair (R OR Q, R) with the pair
for the decoded label. Prior agreement of these two controls
protects **the entire row from X westwards** in the moving frame,
including X at the first contact. The input at the more distant
[nine-cell detector](TWENTY_THREE_RESET.md) must eventually change.
Consequently the controls must change first. The next tile lies
372 rays away, so at least 186 ticks separate contacts.
This proves that the head arrives in time. No table of arrival
times or position counter is needed.

[Protection](../../../Rule30/BobbinRelayRailTwentyThreeStrikeCell.lean) ·
[Local decoder](../../../Rule30/BobbinRelayRailTwentyThreeStrikeClock.lean) ·
[Eventual arrival](../../../Rule30/BobbinRelayRailTwentyThreeStrikeFire.lean) ·
[Motion](../../../Rule30/BobbinRelayRailTwentyThreeStrikeMotion.lean) ·
[Exact readback](../../../Rule30/BobbinRelayRailTwentyThreeStrikeRead.lean)

## What the physical gate does

In the moving frame let Y and Z be the two neighbors west of X.
On the next tick,

```text
X′ = X XOR (R OR Q)
Y′ = Y XOR (X OR R)
Z″ = Z′ XOR (Y′ OR X′)
```

At contact, let e and f be the differences of the two controls
from their untriggered values. X′ changes by e and Y′ by
f AND NOT X. One more tick brings both outputs to the Z gate.
The first command depends only on digits strictly before i.
Exchanging the current digit while keeping those earlier digits
fixed complements X. Either X′ changes for both choices, or Y′
changes for exactly one. Both writes can be masked on one trajectory.

[Independence and tails](../../../Rule30/BobbinRelayRailTwentyThreeStrikeInput.lean) ·
[Gate equations](../../../Rule30/BobbinRelayRailTwentyThreeStrikeGate.lean) ·
[Two choices](../../../Rule30/BobbinRelayRailTwentyThreeStrikeEffect.lean)

## Same prefix, different write on one orbit

The first exceptional **primary** command exists at every tile.
Its control is normally 23-periodic and disagrees between phases
1 and 3. The converter makes the control periodic with a power-of-two
period D = 2^(11(28k+34i+36)) at tile i. A multiple of 46 equals
2+44D. If the control never departed, a shift by 44D would identify
the two different phases.

Choose any prefix ending at i and set P = 46D. Every cell on or
east of the reader's westernmost ray there repeats after P ticks.
For any n, choose j ≥ i+1+nP. The first exceptional primary command
at j occurs at some t > nP. Compare the n+1 ticks

```text
t−nP, …, t−2P, t−P, t
```

At each tick the prefix is identical and its entire subsequent
evolution agrees, relative to that tick. X at j is also identical.
The first n writes give the same answer and the last writes its
complement. This distinction is carried by the intervening region.
At the earlier first **two-control** contact, the analogous comparison
even keeps the full west half-line through X identical. These two
claims can concern different ticks. The period bound is for the proof.
The head never waits for it or uses it to find an address.

[Return of the whole prefix](../../../Rule30/BobbinRelayRailTwentyThreeStrikeEcho.lean) ·
[Primary departure](../../../Rule30/BobbinRelayRailTwentyThreeStrikeTurn.lean) ·
[Repeated operations](../../../Rule30/BobbinRelayRailTwentyThreeStrikeRepeat.lean)

## Replay

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_strike 01001101
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_strike
lake build Rule30.BobbinRelayRailTwentyThreeStrikeRepeat
```

The [replay](bobbin_relay_rail_twenty_three_strike.py) steers on a
packed scalar cone. A second run checks every window and the two
subsequent gate steps on the original rays. With k = 0 and input
01001101, AVX-512 confirmed the first eight contacts at ticks
217, 538, 845, 1152, 1492, 1819, 2141 and 2455. The next two
reported zeros. The idle head was silent through tick 3200.
For 100 and 110, contact at tile 1 is at tick 529 in both cases.
Only 110 changes Y′ there. The primary command changes at 530
on both runs. These [finite tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twenty_three_strike.py)
do not attempt to simulate the large period bound.

For data after the head has passed, [one cell per tile](TWENTY_THREE_STRIKE_PINS.md)
suffices at any known tick to recover every initial digit.

A [timed controlled write](TWENTY_THREE_STRIKE_DIAL.md) uses the first
exceptional primary write to schedule a gate for any positive multiple
of 92 ticks plus one. The three inputs occupy adjacent initial sites.
