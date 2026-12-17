# Two adjacent cells give the marked head

Watch for **01 at sites 7 and 8 on every ordinary tick** of the
[Ribbon](../crest_ribbon/README.md) installation. The input
patch and both periodic backgrounds are unchanged. For every
binary tape of the fixed marked cyclic program (1, 1, 01), with
a one marked at phase 1, the first 01 occurs on the physical row
for the first marked command. If the machine never reaches that
event, the detector is silent forever.

[Glimpse.directCertificate](../../../Rule30/CompassBellCrestGlimpseRibbon.lean)
gives a single-valued simulation, including all intervening ticks.
For zero-based command j the row is taken at

    286 floor(j / 3) + 26 (j mod 3).

Thus a block of three commands takes 26, 26 and 234 ticks. At every
live phase-one command, the two cells contain exactly a zero followed
by the **literal source head**, with an empty tape read as zero.
The detector needs no clock. The schedule only identifies which
rows represent successive commands.

## A physical line of three observations

For the k-th live phase-one visit, let t = 286k + 11.

| Tick | Site or sites | Reading |
|---|---|---|
| t | 17 | Source head |
| t + 11 | 12 | Complement of that head |
| t + 15 | 7, 8 | Zero followed by that head |

[Glimpse.line](../../../Rule30/CompassBellCrestGlimpseHead.lean) also
checks two independent interventions. In a separate orbit starting
from the first row, forcing only site 17 to one causes the first
01 exactly 15 ticks later. Forcing zero excludes 01 for the next
26 ticks including the intervention tick. At the middle row,
forcing only site 12 to b gives zero followed by the complement
of b four ticks later. The simulation uses an unedited orbit.

On input 1011010 the first marked command is 7, at tick 598.
Flipping site 17 at tick 583 or site 12 at tick 594 suppresses
the report then. On the silent tape 0011 each of the same edits
produces a report at 598.

## An arbitrary continuation of the Flare entrance

The time relation holds for every [eight-cell entrance](../../compass_queue/flare_port/README.md)
with a = 9 + 13n. Initialize the periodic wall below a, write
00011110 at a through a+7 and allow **any** continuation starting
at a+8. All entries in the following table refer to first
occurrences on this single orbit. Either none occurs, or all do
with the indicated time differences.

| Sites | Word | First tick |
|---|---|---|
| a+4 through a+8 | 11101 | u |
| a+4 through a+6 | 010 | u + 5 |
| a−1 and a+5 | 11 | u + 5 |
| a−2 and a−1 | 01 | u + 15 |
| −2 through 1 | 0011 | u + 29 + 26n |

The [waiting masks](../../../Rule30/CompassBellCrestGlimpseMask.lean)
exclude both tests in the second and third rows. A launch produces
both at the same tick. For the adjacent pair, a residue of the
periodic wall excludes 01 throughout all eleven phases. Eleven
ticks after the initial 11101, the four cells at a through a+3
are zero. In the [next four ticks](../../../Rule30/CompassBellCrestGlimpseEdge.lean)
a window moving one cell left per tick takes packed values 0,
3, 8 and 10, with the lowest site first. The final two high-index
cells in the last window are 01. Every suffix is covered. Each
of those two sites individually attains both values during the
initial eleven ticks, even on the silent branch.

This shortens the stationary observation and exposes one source
symbol at each monitored command. Ribbon is a special table with
a finite-state description of its pre-mark behavior. The general
entrance theorem supplies no encoder for arbitrary cyclic programs.

## Checks

```sh
lake build Rule30.CompassBellCrestGlimpseHead
python -m research compass_bell_crest_glimpse 1011010 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_glimpse.py
```

The replay observes every tick for the five first-occurrence tests
and checks the three live head readings against direct cyclic tag
execution. Separate trajectories check the two single-cell edits.
Infinite silence follows from Lean.
