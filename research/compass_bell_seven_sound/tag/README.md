# A tag command per pulse

The [Sound oscillator](../overview/README.md) has a normal
13-tick cycle. Its four cells are −3, −2, −1, 0 in that order.
A pulse is 1110 and a break is 0010 in place of 0011. The first
break is also the first failure of cell 0 to repeat its value from
13 ticks earlier. The only alarm test is **0010 at every tick**.

Two installations give different links to cyclic tag computations.
Both use a single initial row followed by ordinary Rule 30 updates.
Interventions below are separate diagnostic runs.

## One physical pulse for every live command

Take exactly the [Series inputs and placement](../../compass_bell/crest_grid_series/README.md).
There is one fixed 36-command binary program. A 1 at phase 15 marks.
Every command through the first mark, or every command forever on
a negative input, has the following behavior.

| Offset | Observable |
| --- | --- |
| 0 | The only 1110 of this command. At a phase-15 visit, the complement of site 4 is the current head. |
| 0 through 11 | All four oscillator cells follow their exact ordinary phases. |
| 10 | At a phase-15 visit, site 2 is the head. |
| 11 | At a phase-15 visit, site 1 is the head. |
| 12 | The face is 0010 if this command marks, otherwise 0011. |

If the first marked command has zero-based index J, the first
oscillator failure is **13J + 12**. Otherwise the oscillator keeps
its phase forever, including along the unbounded writing runs. A
pulse can therefore be recognized from the row and each pulse
before the break starts exactly one live command. The result
includes the first command and every ordinary tick between pulses.

The [Focus wire](../../compass_bell/crest_focus/README.md) follows the active-low
pin to the receiving end. In a copy at **any** command pulse, set
site 4 to the complement of b. Every one of the wire's 13 local
readings gives b, the first twelve oscillator faces stay in phase,
and the final face is 0010 exactly when b is high. When the command
was marked, raising its low pin instead keeps the oscillator in
phase forever. At offsets 10 and 11 respectively, replacing site 2
or site 1 with b also determines the final face. Only the earlier
pin veto here claims permanent suppression.

The installation puts one threshold defect and independent enabled
positions with a sentinel on the 533-site medium. Each eligible
selection at index i can be the first mark. At a single height there
can be arbitrarily many such possibilities as the height increases.
Moving to the next suffix of enabled indices takes just one initial
cell flip. A finite automaton on the literal source tapes cannot give
all the answers. The encoder nevertheless exploits a restricted
comparison family with known spacings. In particular a positive
decision can already be present upstream before the marked command.

## A tap written after unboundedly many generations

For the [Layers program and literal tapes](../../watch_head_canal/layers/README.md),
keep the existing moving Queue, its real command durations and its
prepared western receiver. Use 13m extra stations for arbitrary m.
On input w expanded through d preliminary generations, at least d
nonempty appends precede the last write and more than d commands
execute. All earlier visits have a negative mark report. At the
last write let the elapsed Rule 30 time be T. The same physical
row has the new bit on the moving tap at **41(T + 5 + 13m) + 31**.

If w has an odd number of ones, the written head is the first mark.
For every j ≥ 0 the oscillator at −533j sees its final ordinary pulse
at **130T + 689 + 1677(m + j)**, with its pin four sites to the east
low for the first time on a pulse. Its first error follows twelve
ticks later. If w has an even number of ones, all these oscillators
remain in phase forever with their pins high on every pulse.
At tick T setting the actual written tap high on either history
produces the breaks. Setting it low on either history suppresses
every subsequent break.

This second installation uses a one-use receiver for a time derived
from the raw input. Its moving commands have variable duration and
the oscillator ticks independently during the computation. The
Series and Layers results concern separate physical preparations.
Neither construction provides a compiler for arbitrary tag programs.

## Verification

Import `Rule30.CompassBellApertureSevenSoundExit` and
`Rule30.CompassBellApertureSevenSoundLayers`. The following entries
are relative to `Rule30.Watched.Control.Seven.Edge.Sound`.

| Namespace | Theorems |
| --- | --- |
| Series | `command`, `sim`, `initialized`, `unique`, `exact`, `everyTick`, `heard`, `nonregular` |
| Series | `clocked`, `head`, `active`, `inspect`, `actuate`, `veto`, `one`, `two`, `chosen`, `unbounded` |
| Landing | `strike`, `ongoing`, `signal`, `diagnostic`, `downstream` |
| Layers | `install`, `many`, `delay`, `decision`, `delivered`, `oscillator` |

```sh
make orbit_fast
python -m research compass_bell_aperture_seven_sound_series 1 1 1
python -m research compass_bell_aperture_seven_sound_series 1 1 1 --edit 24783
python -m research compass_bell_aperture_seven_sound_series 1 0 1
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_series.py
```

The first example reaches command 24783 after 645 nonempty appends.
Its 689th visit to phase 15 marks. Both the first period discrepancy
and the first 0010 are at tick 322191. The pin edit and the negative
ordinary row keep cycling through the replay horizon at 463579.
For the much larger Layers times the executable checks the source
and timing arithmetic only. The phase and unbounded exclusion claims
use Lean proofs.
