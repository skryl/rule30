# Two Queue writes followed by a one-cell exchange

The table is (1, 0, 0, ε), with a one marked in phase three.
Each of two ordinary inputs appends two symbols before its first
generated command. At that command the **entire infinite Rule 30
rows** differ in one cell. The cell is the physical Queue tap
for the generated head. Exchanging it exchanges the two complete
continuations. Each original reader accepts either continuation.

The rows are compared at **different elapsed times**. They use
one encoding, with two different initial inverse strips. The
fixed alarm tests only sites −2 through 1 for 0011 at every tick.

| Source step | Phase | Input 101 | Tick | Input 011 | Tick |
| --- | --- | --- | ---: | --- | ---: |
| 0 | 0 | 101 | 0 | 011 | 0 |
| 1 | 1 | 011 | 6,146 | 11 | 6 |
| 2 | 2 | 11 | 6,194 | 10 | 4,118 |
| 3 | 3 | 10 | 39,090 | 00 | 37,014 |
| 4 | 0 | 0 | 40,114 | 0 | 40,086 |
| 5 | 1 | ε | 64,690 | ε | 64,662 |

The aligned cell is site 338,822 for both inputs. On 101, the
first alarm is at tick 716,731. On 011 there is no alarm at any
tick. In two separate diagnostic runs, flipping this cell at
each input's own step three suppresses 101 permanently and
causes 011 to ring for the first time at tick 714,655. Neither
ordinary run uses an edit.

## Preparation

Use a two-tick right-moving frame. Write `F` for one step of
the packed ray, `x ^ ((x >> 1) | (x >> 2))`, low site first.
For input `w`, set `u = w[:3]` and `v = w[3:]`. Let `s` be the
concatenation of the individual productions for ones in `u` if
`u` has length three. Use ε for shorter inputs.

    t = 2*(512 - launch(0,u) + (body(s) << (9 + 3*len(v))))
    n = 26061 + m + 2*max(0,t-39090)
    pin = 29 + 13*n
    pos = pin - t
    high = F^(2*(launch(0,w) % 2048))(0x1c4680f)

Here `m` is arbitrary nonnegative extra distance. The table uses
`m = 0`. Site `pos` begins the 25-bit ray `high` at tick zero.
The program bits read from the persistent header are 100, split
using lengths [1,1,1,0]. Before the opening, the western strip
is obtained by inversion against the boundary pairs of this ray.
The prescribed destination below the pin is the phase-37 Flare
background ending with the 17-bit key 9937. It specifies no
value at the pin. The left exterior has period 143, and the
right exterior is blank.

The opening time and location use the first three bits and the
remaining length. In particular, the duration calculation uses
the actual written word, which on the two displayed inputs is
the whole first generation. The lower strip also uses the
upper boundary history. This is a scheduled installation. It
does not show how to wait autonomously for an unknown first
mark. A common background at arrival does not imply a common
initial western strip.

## Why either reader works

From the site 17 places below the pin, the arriving rays are

    packet(b) = ((0x1c4682e + b) << 17) + 9937

Their western half-lines agree. All 17 key cells and every
site above the pin agree. Let `field = packet >> 2` and
`band = packet >> 3`. Three packed identities suffice.

    F^2048(packet(b) >> 17) = (packet(b) >> 17) ^ 1
    F^524288(field(b)) = field(b) ^ 1
    F^2048(band(0)) = band(1)

The first two locate taps 10 and 18. The third gives the exact
change in age between words 00 and 10 at address 9. The whole
comparison band above tap 18 is the calibrated reference in
both directions, including the infinite blank exterior. The
first wait is 512 strobes on 10, and 1,536 on 00. The two rays
above tap 18 coincide after these respective waits and remain
equal for every subsequent strobe. Both then read the remaining
zero at address 12, wait 12,288 strobes and stop on the empty
word at address 15. The western alarm can still distinguish
which of the two commands occurred.

## Verified interface

Import `Rule30.CompassQueueFlareRejoinAlarm`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin`.

* `fromWord`, `preloaded` and `location` give the finite encoding,
  dummy continuation and dependence of time and location.
* `loaded`, `rawObserver` and `readerEvent` separate the external
  Queue observer from the fixed alarm. For **all words** the
  alarm reports exactly the marked command at step three.
  `silent` excludes every unmarked trajectory. `correct` proves
  equivalence to ever reaching a mark for all words of length
  at most three. Longer inputs can have later marks only, for
  example 1110 marks at step seven.
* `guarded` certifies all preceding raw moves and excludes
  earlier key events, raw marks and alarms. `writes` checks the
  two nonempty raw productions in each history.
* `physical`, `arrived` and `change` give the tap location and
  the exact exchange of infinite rows.
* `only`, `sees`, `firstMove`, `secondRead`, `secondMove`, `done`,
  `final` and `rejoin` certify both continuations in each reader.
  `applied` compares the current raw mark to the physical
  future. `originalFirst`, `negative`, `veto` and `release` give
  the stationary responses.
* The reusable `Fast.Film.verify` in `CompassQueueFastFilm`
  checks large packed iterates through the periodic column
  calculation in `Transit.Film.East`. All finite checks use
  the Lean kernel.

## Replay

    python -m unittest discover -s tests -p test_compass_queue_flare_rejoin.py
    python -m research compass_queue_flare_rejoin --diagnostic

The second command materializes the finite patches, compares
the arriving rows over the entire region that can have changed,
checks both following commands and samples every alarm tick
through the respective predicted positive arrival. The AVX
backends of `preload_fast` and `orbit_fast` make the large
replays practical. Permanent silence follows from Lean.
