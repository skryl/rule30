# The same site reports newly generated commands forever

The [faster detector](../../quick/chime/README.md) now completes each report
31,291 ticks earlier on this same column. The timings below use
the original pair of full Oak words.

The Rule 30 sensor is the [Recur](../field_carry_recur/README.md)
test on site −8720. Its two Oak words start 149221 ticks apart.
The observer tests every start and completes its report at the
last bit of the second word.

Here both outcomes are **oscillators of least period 447663**.
After the input, a new generated one is tested on every cycle.
The reporting branch raises the alarm every cycle. The silent
branch never does. The untimed sensor needs no selector, phase or
turn number. Both source tapes grow without bound.

## Switching the oscillator

On any turn k, flip just the first raw Queue tap or just the
second. Every subsequent physical selector and first wait
changes. On the reporting column the **entire** set of changed
ticks is

```
149221 j + 9228
149221 j + 9230       for all j ≥ k
149221 j + 9232
```

Flipping both leaves this column completely unchanged. The
diagnostic runs have no further interventions. From the start of
the edited turn the entire column coincides with that of a run
whose initial selector was changed by the parity of these edits.
The least period result survives any such edit and any further
finite amount of time discarded.

Two concrete literal inputs have 40 positions each, numbered
from zero. All unlisted bits are zero.

| Ones | Site zero | Source marks | Reports at −8720 |
| --- | --- | --- | --- |
| 1, 18 | 0 | 57 + 64 n | 189740 + 447663 n |
| 6, 17, 34 | 1 | none | none |

Only literal position six enters the physical row. The reporting
column starts on its least cycle at tick zero. The two rows
share **every cell except site zero**. Their first generated pair
has operand zero. It sends the complement of the starting selector
on the real return, which controls the first test. The first
positive reply is on site −1066 at tick 150322. Replacing one
raw tap on that turn suppresses all reports, including the first.

## Generated commands

The general input, first pass and two-contact Rule 30 job are as
in Recur. The 32-phase table still marks a one at phase 25.
Write z(n) for n zeros and B(a,b) for the length 16 or 32
pair from Recur. Define a cycle of length 64 by

```
C(a) = a 1 z(32)   a 0 z(16)   (1−a) 0 z(10)
```

Use the following appendants. All unlisted phases are empty.

| Phase | Appendant |
| --- | --- |
| 0, 1, 2 | B(0,1), B(0,0), C(0) |
| 3, 4 | P(0), P(1) from Recur |
| 5, 6 | 001 z(37), z(16) |
| 16, 17, 18 | B(1,1), B(1,0), C(1) |
| 26, 28 | C(1) C(1), C(0) C(0) |

For an arbitrary m-letter word w, the third pass starts at
source command 96m+72. Every data letter b still gives the pair
B(a,b) with a the incoming state, updated by XNOR. Then comes
C(r) for the actual state r after the data. Cycle n begins with
n+1 copies of C(r). When r is high, the occupied command at
phase 26 writes two new copies. When r is low the other return
at phase 28 does so. The command offsets within C are 0, 34 and
52 for the first heads. The associated second heads are
consecutive. Their phases on a one are 9 or 25.

The physical operands are the input letters followed by 100
repeated. There is no preloaded state sequence. The selector
at the next pair comes back to site zero after 149221 ticks.
Every phase-25 one is exactly the joint high bit on site −1066
at its real second Queue launch. The reporting delay from there
is 39418 ticks. After the input, the exact set of completed
reports is empty for r low and otherwise

```
149221 m + 40519 + 447663 n           n ≥ 0.
```

Take n initial ones, a zero, a bit b and 2q final zeros.
For b high there is one early report at 149221(n+1)+40519,
then the recurring ones above. For b low there are none.
One raw edit on turn n+1 interchanges the outcomes. Two restore
the original. Holding n+2q fixed allows arbitrarily many
different first dates among equal length inputs.

## Scope and checks

The two 40-cell tapes have one common finite encoding between
fixed periodic exteriors. The western period in that theorem is
existential. Every coordinate of the seed is computed by a
finite inverse calculation. For the general family the western
period can depend on the word. During the growing phase the
first-head cell and the pair of reply cells stay at fixed
sites. The first read yields the selector and its phase class.
For an occupied reply the exact phase is recovered. For a zero
reply the local class groups offsets 0, 2 and 4. The first two
general source passes are handled at source level. The menu
stores the original operands and a fixed periodic suffix. The
one-bit physical feedback does not store the growing multiplicity
of cycles or simulate arbitrary cyclic tag programs.

Import `Rule30.CompassBellCrestTempoFieldCarryChimeBell`.
Results in `Queue.Flare.Carry.Chime` include `interpreted`,
`every`, `occurrence`, `detects`, `unbounded`, `tests`, `events`,
`dates`, `interventions`, `difference`, `adopt`, `clock`,
`editClock`, `exactPeriod`, `exactEdit`, `oneBit`, `sourceTwin`,
`reportsTwin`, `twinTest`, `encoded`, `twinGrowth`, `twinContacts`, `twinEdits`,
`bell` and `leastTwin`.

```sh
make preload_fast orbit_fast
python3 -m research compass_bell_crest_tempo_field_carry_chime 0 5 --twin
python3 -m research compass_bell_crest_tempo_field_carry_chime 1 5 --twin
python3 -m research compass_bell_crest_tempo_field_carry_chime 0 5 --twin --edit 1 0 1
python3 -m unittest discover -s tests -p test_compass_bell_crest_tempo_field_carry_chime.py
```

The independent replay uses the exact finite cone through 41000
ticks of the final requested turn. The tests step the literal
table separately and compare every sampled column tick, including
the two intervened runs and the double change. The five-turn
positive example completes at ticks 189740 and 637403.
