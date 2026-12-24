# One periodic path reads the parallel results

The [three successive words](TWENTY_THREE_STRIKE_SPARSE.md) on
widely separated operands also occur in the same order on **one
passive path** on the same run. The observation times include any
one of the [128 triangular instructions](TWENTY_THREE_STRIKE_THREE.md)
on the first three pins. The path itself is periodic up to translation.
Choosing the launch time and recognizing the sparse positions in its
output remain external work.

## The path

Start at tick t and site t−5. Read a bit there and on the following
two ticks, moving east one site per tick. Then move 144 times to the
west and wait 84 ticks. Repeat this 230-tick cycle forever. At the
start of cycle i the time and site are

```text
time = t + 230i
site = t − 5 − 142i.
```

This is precisely the ray of tile i. The head visits **every** tile
and reports all three bits. It takes no part in Rule 30's evolution.
For any launch tick, the first sample of each cycle preserves the
entire input in the sense of the [prefix equivalence](TWENTY_THREE_STRIKE_PINS.md).
In addition, when 19i ≥ t+2, all three samples agree with the nominal
rotation of that tile, even for an arbitrary sequence of stored digits.
Only a finite initial part of a given scan can differ from that rotation.

## Why a slower reader works

At the [first contact](TWENTY_THREE_STRIKE.md) with an operand,
everything on and west of its ray remains intact. If the easternmost
protected cell is high, the cell one place to its west must remain
intact for another tick. The high masks any changing neighbor at
the OR gate. The protected region loses at most one ray in that case
and at most two otherwise.

For all 46 initial phases, the first 246 ticks lose at most 366
rays by this test. Two more ticks lose at most four. The two controls
of the following tile lie 370 and 371 rays west of the first
operand, so neither can have changed by tick 248 relative to
contact. This proves a **249-tick lower bound** between consecutive
contacts. The 230-tick scan gains at least 19 ticks of margin per
tile and restores the nominal 46-tick phase.

[All phases](../../../Rule30/BobbinRelayRailTwentyThreeStrikeSpeed.lean) ·
[Masked propagation](../../../Rule30/BobbinRelayRailTwentyThreeStrikeBlock.lean) ·
[Timing bound](../../../Rule30/BobbinRelayRailTwentyThreeStrikeMargin.lean)

## Two views of one trajectory

When the [sparse construction](TWENTY_THREE_STRIKE_SPARSE.md)
adds a new chosen tile, it is far enough away to be intact both at
the common sample time and when the scanner arrives. Each subsequent
shift by a return period preserves both readings. Consequently all
three words appear together on the designated rays and are also
read on the serial path. The many other samples in between are
unconstrained by this prescription.

Even if the whole eastern part of the circuit must return to a given
earlier phase, a sufficiently distant tile can present any triple
relative to its initial digit. The return preserves all future
samples on the eastern part. In particular, observing more ticks
there cannot distinguish the alternatives on the distant tile.

[Delay and agreement](../../../Rule30/BobbinRelayRailTwentyThreeStrikeSerial.lean) ·
[Head motion](../../../Rule30/BobbinRelayRailTwentyThreeStrikeHead.lean) ·
[Both readings](../../../Rule30/BobbinRelayRailTwentyThreeStrikeTrace.lean) ·
[Arbitrary earlier phase](../../../Rule30/BobbinRelayRailTwentyThreeStrikeExtension.lean)

## Replay

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_serial
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_strike_serial
lake build Rule30.BobbinRelayRailTwentyThreeStrikeExtension
```

The [native replay](bobbin_relay_rail_twenty_three_strike_serial.py)
checks the path against the rays directly. With data 10010001101
and launch tick 350 it visited 5,293 sites for 24 three-bit reports.
The first four were 101, 101, 010 and 101. The margin guarantees
agreement with the nominal rotation from tile 19. The
[tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twenty_three_strike_serial.py)
also compare with an independently packed strip.
