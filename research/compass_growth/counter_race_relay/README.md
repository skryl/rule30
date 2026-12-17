# One late debit controls both a growing run and a stationary alarm

A single Rule 30 cell read by DEC Y selects between two valid
executions of a fixed 13-label two-counter table. One input
halts after two complete transfers. Its neighbor adds a unit
and transfers back and forth forever, growing by one on every
pass. A fixed pattern on sites −64 through 0 fires exactly once
for the halting run and never for the growing run.

The PC observer uses two adjacent raw sites and four external
blind walkers. The alarm reads ordinary Rule 30 cells directly.
It receives no clock, instructions, or walker positions.

## Source table

Start at DOWN with (X,Y) = (0,y), for any natural y. A successful
debit subtracts one. A failed debit leaves both registers unchanged.

| PC | Instruction | Positive or unconditional successor | Zero successor |
|---|---|---|---|
| DOWN | DEC Y | CREDIT | EVEN |
| CREDIT | INC X | DOWN | |
| EVEN | DEC X | GIVE0 | STOP |
| GIVE0 | INC Y | ODD | |
| ODD | DEC X | GIVE1 | MORE_Y |
| GIVE1 | INC Y | EVEN | |
| MORE_Y | INC Y | Y | |
| Y | DEC Y | TO_X | MORE_X |
| TO_X | INC X | Y | |
| MORE_X | INC X | X | |
| X | DEC X | TO_Y | MORE_Y |
| TO_Y | INC Y | X | |
| STOP | HALT | | |

The first transfer moves every Y unit into X. The second moves
every X unit back to Y. The control toggles on each INC Y. Only
the zero exit of EVEN halts. On the other exit each subsequent
transfer has one extra INC at its end.

## The physical choice

For a common padding length m, the input consists of the units
bit of y and m unary slots holding n = ⌊y/2⌋ pairs. All amounts
from 0 through 2m+1 share one finite interval between a period-143
western tail and a blank eastern tail. They also share the
receiver, its release time H = 22m+6, and the possible report time.

The two amounts 2n and 2n+1 use the same inlet. The initial
upper field carries the low digit by one right-moving difference
in the period-eleven background of
[Race Cancel](../counter_race_cancel/README.md).
The lower field comes from two explicit inverse constructions.
One supplies an idle [Balance](../../forward_loom/balance/README.md) receiver
and an empty strip. The other installs that strip at the
appointment T = 22n while preserving the earlier upper orbit.

The first 2n debits see zero at the inlet, which denotes a
positive Y. At T the two launch rows agree **everywhere except
the inlet itself**. The observer has identical finite control
and identical walker positions. Its next instruction is EVEN
on a 1 and CREDIT on a 0. On the longer run the extra CREDIT
reads a literal 1 one site east at T+1. At T+11 the inlet is
necessarily 1. The proof checks all 512 possible continuations
of the 23-cell light cone. No second Y marker is installed.

Changing just this bit at T exchanges the complete future rows
of the two legal inputs. It changes the number of later X visits
and which zero exit is taken at the end of the return transfer.
This is a single-site edit **at the visit**. The two initial
lower inverses can differ at many sites.

## Timing and the protected report

Let g = ⌊(H+18)/35⌋. The receiver uses g complementary test
pairs, one final test for 1 and threshold g. Its pin is at
25,897 + 49,464g. The inlet is H−T sites farther east. The
input-dependent station is placed at that inlet.

The [Sluice](../../watch_head_canal/sluice/README.md) argument transports the
actual DEC Y sample west at one site per tick. At H the sample
occupies the common pin. During transit the field strictly east
of the moving sample may be replaced afresh at every tick,
including the launch and release ticks. The stationary trace
is unchanged. This robustness concerns the alarm channel only.
Such substitutions can invalidate the PC observer's raw reads.

The return transfer reaches STOP or MORE_Y at tick 22y+2.
The sole possible report occurs strictly later, at

    H + 82,472 + 164,529g.

The alarm uses the earlier Y sample in parallel with the X
return. The X exit does not send a second signal to the alarm.
In particular the first release can precede the parity decision.

## Local timing of the return

Each debit takes one tick. A normal credit takes ten ticks.
A bonus credit takes eleven. During the first transfer, each
CREDIT sees a 1 at the site just east of the inlet. The first
one starts a scout, and further starts are ignored while it is
in motion. At the first X debit this scout has a lead of 11y
ticks. The courier released there walks at unit speed while the
scout covers five sites per sixteen ticks. They meet at 5y and
return together in 6y more ticks. The station tests only for the
scout's presence at home. Thus the first zero is read after y
successful X debits, including the case y = 0.

While one pair times a debit leg the second pair measures its
credits. At each growing return the extra eleven ticks add
exactly one unit of lead. Swapping the two roles is a finite
control operation. Neither walker teleports. The positions
supply external unbounded memory, and the growing continuation
needs no further raw input. The inlet position and appointment
are prepared from the pair count. The table decides the low bit
of one input register. A general physical two-counter computer
or a receiver awaiting an unknown future test remains open.

## Checks

Import `Rule30.CompassGrowthCounterRaceRelayResult` and open
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay`.

| Theorem | Claim |
|---|---|
| `uniform`, `footprint` | All y in the padded family, fixed tails and exact stationary trace |
| `At.advance`, `Follows.timing` | Each ordinary instruction, including its intermediate ticks |
| `contactState`, `interchange`, `alternative` | Identical observer state and one-site legal exchange |
| `testing`, `halting`, `growing` | Source and observer visits on one orbit, through every growing return |
| `protectedFlight` | Alarm under fresh eastern replacements at every transit tick |

```sh
lake build Rule30.CompassGrowthCounterRaceRelayResult
python -m unittest discover -s tests -p 'test_compass_growth_counter_race_relay.py'
python -m research compass_growth_counter_race_relay 15 --legs 18
python -m research compass_growth_counter_race_relay 3 --flip --full
```

The default replay keeps the exact rays for every raw station
read and flight tick. The full replay also constructs the western
inverse and checks the detector at every tick through 24 ticks
past the report time. For y = 3 the unedited run is silent.
Flipping the cell at tick 22 changes the source continuation to
that of y = 2 and yields a single report at 247,029. Lean proves
the infinite trace in both cases.
