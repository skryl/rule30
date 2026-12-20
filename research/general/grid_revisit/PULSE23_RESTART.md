# The generated zero bit starts another count

The [23-trit register](PULSE23.md) can now test a count, write the result
to a single Rule 30 cell and use it as the starting value of a fresh
arithmetic computation. The transition is

```
old count J  ── zero test ──▶ q = [J = 0] ──▶ next count M + q
                             one raw cell    M independent + instructions
```

The two operand sizes have no fixed bound. The old count is consumed. The
new one can take further additions, holds, legal decrements and zero tests.
The installation depends only on instructions and input. It contains no
computed intermediate answers.

For example, put three additions, two holds and three decrements after
the first test. The block counts up to either 3 or 4, returns to 0 or 1
and reports its own zero bit. Flipping just the first wire reverses that
second answer. Any number of balanced blocks can follow.

## Replaying it

Run these commands from the repository root.

```sh
python -m research.general.grid_revisit.grid_revisit_pulse23_restart --pin 1 --blocks '+-?+++..---?++-??'
python -m research.general.grid_revisit.grid_revisit_pulse23_restart --pin 1 --blocks '+-?+++..---?++-??' --flip 0
python -m unittest discover -s tests/python/general -p test_grid_revisit_pulse23_restart.py
```

A question mark separates blocks. Every block, including the final one,
has a zero test. An empty block tests its incoming value. A decrement
requires a positive count. The two runs report these counts.

| Block | Ordinary | First wire flipped after sampling |
|---|---:|---:|
| `+-` | 1 | 1 |
| `+++..---` | 0 | 1 |
| `++-` | 2 | 1 |
| Empty | 0 | 0 |
| Empty | 1 | 1 |

The fast replay uses one exact inverse retiming on a finite prefix and
samples forward with `orbit_fast` where available. A diagnostic starts its
changed suffix from the actual wire epoch. The replay reads pulses and
their end markers to display the counts. The machine's next block uses
the physical wire, independently of that display.

## Geometry

Number moving rays east to west. At ordinary time `t`, ray `r` is the
physical site `t−r`. If a count ends its command block at ray `n`, its
first profile trit is cold for positive counts and warm or hot for zero.
The ten-bit word `0x1e6`, least significant bit first, converts this
distinction into `q` at ray `n+8` after one inverse scan. The preceding
state is always hot. The next cell is always high. The entire unread
suffix is identical on either branch.

The following 167 rays form the receiver. After 26 more scans its output
is zero pulses for a low wire and one pulse for a high wire. In either
case it ends with one of `102`, `121`, `212`, exactly the three profiles
accepted by the signed commands. A separate five-bit selector at the
receiver can realize all eight predicates on a trit, with bit 2
complementing any selected predicate.

The [receiver proof](../../../Rule30/GridRevisitPulse23Restart.lean)
accepts unrestricted profile tails. At every ray it carries a common
prefix and a set of possible five-trit suffixes. A common extension
permits the next suffix to take any continuation satisfying the local
three-trit law. The [table checker](../../../Rule30/GridRevisitPulse23Machine.lean)
verifies every one of the 225 used transitions between 218 sets. The
[certificate](../../../Rule30/GridRevisitPulse23RestartCheck.lean)
can be regenerated with
`python -m research.general.grid_revisit.grid_revisit_pulse23_restart_certificate`.
Lean checks the table independently.

[Wire](../../../Rule30/GridRevisitPulse23RestartWire.lean) proves that
overriding the raw cell sets the next count to either value.
[Chain](../../../Rule30/GridRevisitPulse23RestartChain.lean) proves
`Contact.add` for every fresh operand and `run` for arbitrary finite
sequences of signed blocks. [Orbit](../../../Rule30/GridRevisitPulse23RestartPhysical.lean)
gives increasing ordinary dates for any chosen two reports, including
the effect of changing just the first cell on all intervening arithmetic.

These forward dates use expanding powers of two. The reports move and
their dates depend on the instruction geometry. No stationary all-time
alarm or universal program execution follows from this test. A key open
task is retaining a second independent running count while performing
the comparison.

## Infinite command streams

[Stream](../../../Rule30/GridRevisitPulse23RestartStream.lean) constructs
the time-zero tape for an infinite sequence of blocks by stabilization of
finite prefixes. Both possible inputs share all but ray 79. On any legal
execution, [Schedule](../../../Rule30/GridRevisitPulse23RestartSchedule.lean)
gives a strictly increasing sequence of ordinary dates and proves that
each generated wire supplies the input to the next arithmetic block.
Periodicity of the raw tape for this infinite construction remains
unproved. Finite programs have the separate periodic-exterior result.
