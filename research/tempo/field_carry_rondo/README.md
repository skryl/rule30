# A generated 0110 reaches a stationary Queue reader

A [Chime](../../watch_head_canal/chime/README.md) write sends a
[Canal packet](../../watch_head_canal/overview/README.md) west. **Every 41 sites it
reconstructs 0110.** Each receiving station sees that marker for
the first time 24 ticks after the preceding station emits its
packet. The new station gives a complete local Binary pop 93 ticks
after the marker. Thirteen ticks after that pop its oscillator fails.

Test **sites 30, 6, 7 and 8**, in that order, on every tick.
At the final station these are absolute coordinates. No earlier
tick yields 0110. All higher data beyond an incoming packet's
sixteen bits can be arbitrary.

| Elapsed from marker | Sites | First event |
| ---: | --- | --- |
| 0 | 30, 6, 7, 8 | 0110 |
| 93 | 1 through 7 | 1100010 and complete singleton 1 parse |
| 95 | 5 | High frontier of the empty successor |
| 105 | 0 and 1 | 01 and the new packet |
| 106 | −3 through 0 | 0010, first thirteen-tick disagreement at 0 |

The seven-bit word is read from left to right. It is packed as
0x23 with the least significant bit first. The active singleton
uses a two-tick Binary clock with right boundary 7, seed 0x123
on sites 1 through 9, an intact western medium at phase 12 and
initial age 9. Its raw program is ε, 0010. The first command is a
deletion. Its head at site 5 reads low. Two ticks later the next
tap has reached the same site and reads high. The complete parser
accepts only address one with the empty tape then.

In a separate diagnostic run replace the four sites at the
instant the marker occurs. Among the sixteen assignments only
0110 produces **any** terminal singleton parse on the entire
history. All fifteen alternatives prevent both the outgoing
packet and every later oscillator loss. They also exclude the
seven-bit word forever. Each replacement is made on a copy of
the actual orbit. There are no changes in the ordinary run.

Four other diagnostics each change one site. Flipping site 8
at elapsed time 84 or 86, or site 5 at 93, prevents every terminal
singleton and every clock failure. Flipping site 5 at 95 leaves
the completed read at 93 intact but still prevents every loss.

## Why the result composes

The incoming packet sits at the station 41 sites to the east.
Until it reaches that station the four marker cells lie in the
periodic western medium. No phase of that medium contains the
specified 0110. During the crossing, all possible continuations
share a common prefix on each row. At tick 24 the first 49
positive cells read 0xc0964c41e974. This fixes all four marker
cells. At tick 117 the low nineteen cells read 0x5fd23.
They determine the complete comparison bands of the local pop.

The ordinary transfer takes 129 ticks. The [inductive proof](../../../Rule30/CompassBellCrestTempoFieldCarryRondoWave.lean)
puts the same marker and packet at every later station. For
fourteen incorrect assignments a quiet lock is certified in
thirteen ticks. The remaining assignment 1110 needs a longer
[finite proof](../../../Rule30/CompassBellCrestTempoFieldCarryRondoTable.lean).
In the latter case the earliest phase-zero lock can even be
one tick **later** than the original loss. Every intervening
tick is checked. No lock state admits 1100010.

## The source and its limits

Use Chime immediately at site 533n for any positive n. The
original writer generates 0110 after 170 ticks and exposes both
ones after 182 ticks. There are 13n packet transfers. The first
stationary marker occurs at 1063 + 1677n. For n = 1 the marker,
singleton, empty successor and first loss occur at ticks 2740,
2833, 2835 and 2846.

[Carol](../field_carry_carol/README.md) supplies arbitrary late
launches with no final test on a supplied infinite stream. Its
finite encoding uses the growing Clave source and the Siren
compiler. On that family the following conditions are equivalent.

* The compiled source ever contains adjacent ones.
* The receiver reads 0110 on the four fixed cells.
* It reads 1100010 on seven consecutive cells.
* The complete local singleton parser activates.
* Site zero ever loses its thirteen-tick rhythm.

If turn j is the first marked test, subtract 106 from Carol's
loss date to obtain the first reconstructed 0110. On input 001
this is tick 2374109. The first local pop is at 2374202 and the
first loss at 2374215.

One additional diagnostic reaches back to **any earlier miss**.
Invert the actual low tap at site b+57 on that earlier launch.
A permanent lock forms at b+41 after 573 ticks. The later genuine
writer, its raw program, earliest complete 0110 successor, four
written bits and two returned highs all survive. The alarm is
still suppressed. The [cone proof](../../../Rule30/CompassBellCrestTempoFieldCarryCarolRetained.lean)
handles arbitrarily many intervening misses.

The marker is recognized in the incoming packet field described
above. Arbitrary occurrences of 0110 on unrelated backgrounds do
not have that guarantee. The carrier is a regenerative signal,
and the local Queue jobs are separate computations. The terminal
pop consumes a singleton. It does not exhaust the growing Siren
queue. In the finite input family the existence of a one on the
literal input already decides positivity. Earlier negative slots
are copies of the periodic medium. The open problem is to release
the packet from an unrestricted growing Queue at its actual first
marked command.

## Checks

Import [RondoResult](../../../Rule30/CompassBellCrestTempoFieldCarryRondoResult.lean)
in namespace Rule30.ForwardLoom.Rondo. See Arrival.recurrent,
Arrival.responds, Wired.drains, Wired.pin, Wired.erase, standalone,
precise, stream, generated, trigger and missed.

~~~sh
lake build Rule30.CompassBellCrestTempoFieldCarryRondoResult
python -m unittest discover -s tests -p 'test_compass_bell_crest_tempo_field_carry_rondo.py'
python -m research compass_bell_crest_tempo_field_carry_rondo 1 --controls
python -m research compass_bell_crest_tempo_field_carry_rondo 2 --stream 001
~~~

The ordinary replay checks each crossing, compares the marker
and signature every tick at the last station and follows the
clock until the first bad reading or a proven quiet prefix. The
optional stream check scans the seven-site signature from time
zero on the full Carol input cone. It can be expensive.
