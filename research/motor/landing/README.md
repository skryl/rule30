# A distant bit turns the moving reader back toward site zero

Change one literal input cell while keeping every other cell fixed.
The [Ribbon carrier](../../compass/ribbon/README.md) delivers its value to a
[steering word](../../quick_library/steer_word/README.md). A one sends a signal
back to site zero. A zero lets the reader travel east forever.
An 18-cell instruction near the input can reverse the two meanings.
The input distance and wait before detection have no common bound.

The same preparation works for either bit, either instruction and
every continuation to the right of the bit. Even the whole history
of the target is common until its write. [Lean proves these statements](../../../Rule30/MotorLanding.lean)
on ordinary Rule 30 orbits.

```sh
make orbit_fast
python3 -m research motor_landing 0
python3 -m research motor_landing 1 --invert --wake 101101111000
```

| Level | Input site | Write tick | Write site | Decision tick | First signal on the accepting replay |
|---:|---:|---:|---:|---:|---:|
| 0 | 34,837 | 808 | 34,895 | 819 | 120,135 |
| 1 | 78,070 | 1,818 | 78,229 | 1,829 | 269,398 |

The last column records finite replays. The proof establishes eventual
detection or permanent silence, including the entire time before the
write. The [station](../../quick_library/steer_signal/README.md) checks its own
time trace at site zero for `10?????????0` starting at any tick.

## The last two ticks of delivery

Write B for the input XOR the instruction bit. Number rays by physical
site minus tick. A common left patch is computed before launch.
For level n let

```text
T = 808 + 1010 n
R = 42 T + 48 + ((−18 T − 12) mod 137)
J = R + T − 36
input site = R + 750 + 909 n.
```

At tick T − 1, rays R, R + 1 and R + 2 hold `1, 0, NOT B`.
One ordinary Rule 30 update writes B at ray R and 1 at ray R + 1.
All lower rays still agree with the reference row. In physical
coordinates this makes the period-137 plate up to J, the 30-cell head
at J and an eight-bit payload prefix at J + 30. The write supplies
bit six, numbering from zero.

| B | Low byte | Eleven ticks later |
|---:|---|---|
| 0 | 85 hexadecimal | Restored eastbound marker |
| 1 | c5 hexadecimal | Brake followed by a westbound return |

The [prefix proof](../../../Rule30/MotorLandingDetect.lean) allows any higher
bits. The decision itself is a cell at J + 27. The eastbound marker
keeps the station on the quiet periodic plate forever.

## Which computation can deliver a bit?

[The interface](../../../Rule30/MotorLandingChannel.lean) uses only the two
rays next to the target until the last update. They follow a common
reference clock before tick T − 1. At that tick the near ray must be
zero and the next ray must carry NOT B. The OR of the latter ray and
its next neighbor must be one. The [cable proof](../../../Rule30/MotorLandingWire.lean)
instantiates these requirements with the existing signed launcher.

[The preparation](../../../Rule30/MotorLandingPreimage.lean) uses left
permutivity to reconstruct rays through R for the reference clock.
The prescribed row at tick T has the plate, head and a zero at the
target. The inverse is used only to encode the input. The [finite
encoder](../../../Rule30/MotorLandingEncoding.lean) leaves the same period-137
left tail and a blank right tail for all finite inputs.

Changing n changes the preparation. There is a chosen transfer time
for each geometry. This gives one unbounded family of read distances.
It leaves open a controller that can request and consume another
unknown input on the same orbit, without a prepared handoff time.

## Verification

```sh
lake build Rule30.MotorLanding
python3 -m unittest discover -s tests -p test_motor_landing.py
```

The [replay](motor_landing.py) checks both reference rays, the
write, the restored plate and head, the physical decision and the
station trace. The [tests](../../../tests/python/motor/test_motor_landing.py) include
independent Python replay through the decision and native replay
through the return.
