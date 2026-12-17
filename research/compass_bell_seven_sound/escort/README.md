# Escort sends one terminal flag through a full Canal crossing

For **any marked cyclic tag program and input**, an actual last
singleton of [Drain](../../general/drain/README.md) writes a reserved flag. On the same
unedited Rule 30 orbit, one bit of that write launches a
[Canal](../../watch_head_canal/overview/README.md) packet. Forty-one sites west the packet
regenerates on tick 129. A stationary oscillator misses its return
on tick 130, resumes its original phase on tick 139 and later
supplies a second decision. That decision uses the first deviation
after repair and a two-tick wait. No tap distance or second date
enters the decision rule.

The reduction still needs an **external reader to start at genuine
Queue openings**. On every accepting run exactly one such opening
reports. At arbitrarily late other ages the very same apparatus
can report off route, even on a rejecting input. Each receiver is
stationary for its entire experiment. Its location generally changes
between experiments.

## From an empty-queue halt to an actual launch

The program and input go through two binary compilers.

1. [Drain](../../general/drain/README.md) has a unique terminal one, alone on tape,
   precisely when the original program marks. This is the last
   command before exhaustion. Its index h satisfies L divides h+1,
   where L is Drain's even period.
2. [Tide](../tide/README.md) runs this compiled
   program. Its input appendant writes the Drain seed from a fixed
   boot tape. Its marked appendant sends the 60-bit flag F below.
   Tide itself keeps running after the simulated halt.

```
F = 0110 0110 0110 0001100110011 0^35
```

Inspect the second command of every even-indexed packet. At packet
i, this is raw command k = 60i+1 and Queue address j = 3k. Every
eligible launch time T = Pn has residue 3P modulo 13. The physical
tip is q = tap(j+1)+T. Its polarity in this installation is low
for a logical one.

The first marked raw instruction is 60L+60h+47. After that pop
the tape contains twelve residual bits followed by F. Thirteen
more pops put the second flag bit at the front, at packet
i = L+h+1. This i is even. The whole tape is now the last 59 bits
of F, called the crest. `Source.Delivery.fifo` identifies the one
moving ray carrying the second bit through every intervening
launch. A single edit on this ray in a diagnostic copy at any time
through receipt vetoes the guarded delivery. An edit at the birth
of the bit also rules out every high parse at its FIFO depth on
those launches.

## An undriven receiver

Place the receiver at b = q−57. Read the 56 sites b+1 through q−1
at the opening, with the lowest site first. They must give
`0x15b6b43a3761b3`. This guard omits q. On a real flag arrival the
western medium through q−16 begins in phase 11. The low tip
completes `0xadb` on the sixteen sites immediately east of q−16.

| Tick relative to T | What the unedited orbit does |
|---|---|
| 0 to 129 | The same cell b follows the 13-clock starting at phase 12 |
| 129 | First 01 at b,b+1 and a fresh 0xadb at b+1 through b+16 |
| 130 | Site b is zero in place of its expected one |
| 131 to 138 | Site b reads 11111101 |
| 139 | A prefix of eleven bits east of b reaches 2040 at phase 8 |
| After repair | Site b follows the original phase up to a first new deviation |
| Two ticks after that deviation | A second deviation accepts, a normal sample rejects |

The first crossing attains the [Frontier](../../watch_head_canal/frontier/README.md)
bound. The proof allows any eastern continuation. Changing only the
tip at launch gives `0x8adb`. Every clock sample through tick 129 is
unchanged. There is no 01 through tick 129 and no loss at tick 130.
On any proposed opening row the guard and successful first trace
already force the tip low. The proof of this converse uses a finite
prefix certificate under an arbitrary eastern bit each tick.

## What the late decision checks

Before the terminal flag, all genuine selected launches have a
logical zero head and fail the initial test. This includes every
selected launch if the original system never marks. After the first
flag, each packet consumes one flag and writes two. Every later
selected launch therefore has a complete flag behind its crest.
These later flags really cross the canal and break the clock.
The second test rejects them.

In moving coordinates put r = tap(j+179) and D = tap(j+1)−57−r.
The first differing ray of the crest alone and the crest followed
by a zero and any suffix is exactly r. The two incident rows agree
strictly east of r. Thus the receiver follows the reference up to
tick D on the single flag and through D−1 on a train. Left
permutivity forces the train's deviation at D. Three preassigned
rays r−1, r−2 and r−3 give the following outcomes.

| Remaining tape | First deviation after repair | Sample two ticks later |
|---|---|---|
| Crest alone | D+1 | Another deviation |
| Crest followed by zero and any suffix | D | In phase |

The period-13 comparison discovers this event as it happens.
`Ring` contains no D. A separate, externally timed test
`Sounded` checks the reference through D. At *any* launch of a
complete tape at the same address, `Calibrated.classify` proves
that this timed test passes exactly the crest alone. In particular
all longer complete tapes and the shorter same-phase counterfeit
from Tide fail it.

## Why the installation can be prepared

Two even dyadic returns move the first changed tap by at least
three sites. This gives D ≥ 210. Each candidate first gets a full
temporary western medium. Eight repair samples place the restored
prefix inside the Canal lock. The restored medium changes under
every moving dyadic shift, so a finite search still finds each
later tap. The preparation retains only the required part of that
medium and installs the three additional assignments. Even packet
spacing leaves room for the next installation.

The pointwise computable board covers every trial, without a
periodicity guarantee on its western end. Each finite prefix uses
the ordinary periodic exterior. Neither requires a source execution
to prepare it. `Source.journey`, `Source.recognizes`,
`Source.onPrefix`, `Source.distinct`, `Source.nonhalting` and
`Source.after` give the correspondence and its scope.

## The remaining false positives

At a fixed address the eastern tag and the full timed test together
pick exactly one residue of the absolute Queue age modulo 2^(j+180).
Among complete launches at that address they force the exact singleton
flag. Yet a crest at another address need not have been sent by a
reachable command. `Source.offRoute` proves such counterfeits at
arbitrarily late ages on every installed orbit, with matching phase
and both positive tests.

Even at one fixed moving aperture `Source.sameRay` proves arbitrarily
late replays at the same phase. Any specified moving half-space of
the original trajectory, from installation through the entire future,
has an exact translated copy. This can include any finite history
of the stationary receiver. The theorem concerns moving translates.
It leaves open a continuously armed detector at one fixed absolute
site for the whole computation.

## Reproduction

Import `Rule30.CompassBellApertureSevenSoundPortEscort` and open
`Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort`.

```sh
python -m research compass_bell_aperture_seven_sound_escort --word 1
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_escort.py
```

On the sample input Drain's last one is pop 1547. The first selected
flag arrives at packet 1634, raw command 98041. The replay executes
the literal binary tables and checks ordinary Rule 30 receiver
cones separately. Its adjustable delay exercises the two local
histories. The global correspondence at astronomical ages is proved
in Lean.
