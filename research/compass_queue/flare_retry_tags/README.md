# Reading the two trials from a moving window

On the [Retry](../flare_retry/README.md) board, a single moving window
recognizes the first successful marked launch on all four inputs. The
ordinary stationary detector still reads `0011` at sites −2 through 1.
The new reader travels east one cell per tick. Its address is the rightmost
one in the current row minus 25, so locating it from the row alone uses a
global condition on the blank tail.

Write the 22 consecutive cells starting at that address as an integer,
lowest site first. Split them into a low 14-bit field and a high 8-bit
field. Accept when either the low field is `0x1420` or the high field is
`0xaf`. Both tests are made on every tick. The high test includes the
initial active tap. The low test includes the generated tap at tick 790.

| Input | High test | Low test | First stationary hit |
| --- | --- | --- | --- |
| 00 | never | never | never |
| 01 | never | 790 mod 1024 | 4451 + 26n |
| 10 | 0 mod 32 | never | 194 + 26n |
| 11 | 0 mod 32 | never | 205 + 26n |

`Retry.Edge.matchFirst` equates the first moving hit to the exact launch
time of the first successful raw Queue report. `Edge.returnAfter` puts
the stationary hit strictly later. `Edge.reaches` proves agreement on
eventual occurrence. Later moving hits can be off strobe, even on an
exhausted source. For example the moving reader on 11 fires again at 32.

## Single-cell interventions

Change one cell at the given tick and continue ordinary Rule 30 from
that row. Addresses in the table are relative to `site n = 9 + 13n`.
Times count from installation.

| Original | Tick | Address | First moving hit | First stationary hit |
| --- | ---: | ---: | --- | --- |
| 10 | 0 | 32 | never | 711 + 26n |
| 11 | 0 | 32 | 790 | 4451 + 26n |
| 01 | 6 | 27 | never | 392 + 26n |
| 01 | 790 | 804 | never | 4528 + 26n |

`Edge.veto` proves permanent absence on the three silent edited orbits.
Changing 11 produces the exact 01 board. The two edited 01 rows still
produce a stationary hit, so these interventions establish permanent
rejection only for the moving reader. These comparisons are diagnostics
outside the initialized simulation.

## Recovery and simulation

The last twenty bits through the rightmost one on an ordinary orbit
determine both original input bits. To decode them, iterate the moving
map `z ^ ((z >> 1) | (z >> 2))` for at most 512 inspections until one
of the four original 20-bit words appears. `Decode.decode` and `Edge.read`
verify this lookup for every tick. Equality of full snapshots now implies
the same input and the same moving endpoint. The initial boards for that
input differ only by translation. Aligning the endpoints gives equality
in a common moving frame. The arbitrary-tick congruence theorem
`Fast.Clock.sameResidue` forces identical elapsed times, and then identical
station counts. `Retry.unique` includes all ticks after an alarm.

`Retry.simulation` uses the stationary detector. Before the first mark,
a missed initial trial advances by 6 ticks to the second command. Its
write advances by 784 ticks on 01 or 48 ticks on 00. The exhausted 00
source then idles one tick at a time. `Retry.single` proves that every
related row has just one related source state across all four inputs and
all station counts. This family has two input bits and at most two marked
trials. It does not cover arbitrary cyclic tag programs.

## Checks

Import `Rule30.CompassQueueFlareRetryMatch` for all seven modules.
The period proofs close the entire upper 26-bit ray word, with cycle
lengths up to 4096. Run `python -m research compass_queue_flare_retry_tags` for
an independent light cone replay of all four inputs and four edited
trajectories. Run `python -m unittest discover -s tests -p
'test_compass_queue_flare_retry_tags.py'` for the six checks.
