# Compare a generated mark with a second physical bit

Alder uses a stored Queue mark as an operand. On each job the
ordinary Rule 30 evolution brings the stored result and an independent
bit to sites +2 and −2. Three ticks later **site +1 holds their XOR**.
One fixed 13-cell detector reports the result on every job. A finite
list of any length runs from a single initial patch.

## Inputs and outputs

Each job is a triple abd. The first two bits are a Queue tape for
appendants (ε, 1) with phase 0 marked. The first launch at tick zero
drops a. The second launch consumes b at tick 6 if a is zero and tick
2 if a is one. The third launch has tape 1 at tick 790 or 786 when b
is one. Otherwise its tape is empty at tick 54 or 50. Hence the
**third launch** is marked exactly when b is one. Any earlier mark
is ignored by this comparison. The western installation supplies d
independently of the Queue tape.

For job i add 27449 i to the following ticks, starting with job zero.

| Relative tick | Site | Physical bit |
| ---: | ---: | --- |
| 4849 | −2 | d |
| 4849 | +2 | b |
| 4851 | +2 | complement of b |
| 4852 | +1 | b XOR d |

Test **0x1a15 at sites −10 through +2** on every tick, lowest bit
first. It fires exactly at tick 4852 of every job where b differs
from d. There are no other reports, including after the last job.

[Ready.start, Ready.write and Ready.read](../../../Rule30/HiddenTileAlderQueue.lean)
give complete parses on the actual moving bands. Ready.moves proves
the raw waits and Ready.report identifies comparison against the
third marked predicate. Ready.operands proves the four physical bit
values above. [Alder.encoded](../../../Rule30/HiddenTileAlderCode.lean)
accounts for the entire detector history.

## Change one operand or both

Each test uses a separate copy of the orbit. When b is one, a
single flip on either of the two indicated moving heads changes
the stored operand to zero. The chosen launch loses every
positive-head parse. A flip on the later operand inverts d.
Every combination with at most one Queue edit and one late edit
per job is allowed, across the entire list.

| Contact | a = 0 | a = 1 |
| --- | --- | --- |
| Writer | tick 6, site 72 | tick 2, site 71 |
| Generated | tick 790, site 849 | tick 786, site 849 |
| Late operand | tick 4849, site −2 | tick 4849, site −2 |

Either single change toggles exactly this job's report. Changing
both restores the original report schedule. On the late row,
ordinary inputs differing only in the chosen d differ in exactly
one physical cell over the **entire infinite row**. They can differ
at many initial positions. These statements are proved by
[literal and subsequent](../../../Rule30/HiddenTileAlderLate.lean),
[vetoWriter, vetoGenerated and lateBit](../../../Rule30/HiddenTileAlderVeto.lean)
and [combined](../../../Rule30/HiddenTileAlderIntervene.lean).

## Construction

The [Birch](../birch/README.md) handoff now leaves four free
positions at sites −5 through −2 when the stored mark is ready.
They read 101d in spatial order. A stripe through site −6 grows
far enough right to exclude any further reports by tick 4858.
[Gate.report and Gate.bits](../../../Rule30/HiddenTileAlderMotion.lean)
verify the nine intervening rows. The earlier active interval
is covered by [the common western columns](../../../Rule30/HiddenTileAlderEarly.lean)
and the last 4999 recovery ticks by
[the reverse strip check](../../../Rule30/HiddenTileAlderGuard.lean).

An N-job patch has 5011 + 109796 N cells starting at −22 − 109796 N.
The tails indexed outwards are 01 and the low-first 26 bits of
0x1ca53f4. The first Queue field still uses only the [Reed](../reed/README.md)
spacer and taps. At fixed a and d, changing the first b changes just
its one physical input tap. A backward installation pass prepares
the later jobs and operand cells. Their values never depend on
an evaluated XOR. Each job starts a fresh Queue instance. Passing
a generated symbol between successive Queue instances remains open.

## Replay

Import Rule30.HiddenTileAlderIntervene. Run the following finite
light-cone checks with no boundary inputs.

~~~sh
make hidden_tile_pin orbit_fast
python3 -m research hidden_tile_alder 110011101
python3 -m research hidden_tile_alder 110011101 --flip 1 child
python3 -m research hidden_tile_alder 110011101 --flip 1 child --flip 1 late
~~~

The original reports are at 4852 and 59750. Flipping the middle
job's generated head adds 32301. Flipping its late operand as well
removes that extra report.
