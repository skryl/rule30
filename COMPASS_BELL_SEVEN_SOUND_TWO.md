# Detecting the loss of a local oscillator with two zeros

In the same Rule 30 row as the tag computation, read sites −32 and −31 on
**every tick**. Stop at the first `00`. An observer with one bit of memory
can instead read site −31 alone and stop at the second consecutive low.
On all the packet trajectories below these two tests stop together. Both
witness the first failure of that site's 13-tick rhythm. The observer
needs no command count, phase reference or external clock.

The root import is `Rule30.CompassBellApertureSevenSoundMinimal`. Names below
are relative to `Rule30.Watched.Control.Seven.Edge.Sound`.

## Single-site rhythms

| site | one normal cycle starting at tick 0 | two-sample test |
| --- | --- | --- |
| −7 | `1011011010101` | `Echo.hears` |
| −31 | `1110101110101` | `Two.hears` |

Both words have least period thirteen and isolated zeros. In each positive
case the site agrees with its word until a missing high. The value one
cycle earlier was high. Every previous comparison a cycle apart agrees.
See `Echo.fundamental`, `Two.least`, and the `Error.first` and `Error.lost`
theorems. `Two.unary` gives a lower bound for the spatial test in this
western medium. Every site at or west of zero visits **both** colors
within thirteen ticks on every silent Shell installation. No single
fixed color at any one of these sites can serve as an all-tick alarm.

Write F for the first four-cell `0010` phase failure on the positive
packet trajectories. Each entry is a first occurrence.

| tick | observation in increasing site order |
| --- | --- |
| F | `0010` on −3 through 0 |
| F + 12 | `000` on −8 through −6 |
| F + 13 | second low on −7 |
| F + 97 | `01` on −31 and −30 |
| F + 98 | second low on −31 and spatial `00` on −32 and −31 |

The −7 result needs only a first hit at phase eleven on the original
Canal inlet. `Echo.response` exhausts the 64 possible eastern endings of
its light cone. `Echo.carry` and `Echo.along` then handle the whole
history. The −31 result uses the Canal packet certificate.
`Two.passage` verifies each of its first 99 steps over every allowed
continuation. `Two.both` combines this finite computation with the
arbitrarily long healthy prefix.

## Repeated local sensitivity

Assume only the normal initial field through site −31. All sites to
its east are free. As long as the rhythm holds, a low on −31 means
that site −30 is a live input. At phases 3, 5, 9 and 11 a high there
forces another low on −31 by the Rule 30 update. A low there gives
the expected high. Other phases ignore that neighbor.

`Two.listen` proves the equivalence between some live high, a spatial
`01` at the inlet, and a temporal `00` at the oscillator. In their
absence the word repeats forever. `Two.filled` proves the direct
single-cell diagnostic at any sensitive phase. `Two.natural` refines
the unedited case. A first request at phase 11 is impossible. Among
all 512 eastern endings at phase 3, none produces low inputs on phases
3, 5 and 9 followed by a high on phase 11. The other three phases occur
in the short replays. The simultaneous spatial `00` theorem above uses
the additional packet hypothesis.

## Actual tag trajectories

* `Two.guard` covers every original gate, including disabled gates.
  An active guard has F = 1143 + 1677m.
* `Two.gridBoth`, `Two.gridEcho` and `Two.gridVerdict` use the original
  command-per-cycle Grid Series rows. The first marked command J gives
  F = 13J + 12. A negative has perfect rhythms forever.
* `Two.current` and `Two.detects` work on every Current row at every
  station translated west by 533j. For contact time T the first
  four-cell failure there is F = 130T + 961 + 1677j. `Two.irregular`
  proves nonregularity on the input side for both single-site tests
  and the two-cell alarm.
* `Two.sim`, `Two.command` and `Two.after` apply to the paired
  Envelope compiler with positive contact time, including every Late
  pair. `Two.inside` puts the full table of observations inside the
  marked command at all stations j < T.
* `Two.uniform` gives one simulation on the full Extended Tide family.
  `Two.ordinal` equates the moving Queue report, source mark and existence
  of the literal two-cell alarm inside the same command interval up
  through the first mark. `Two.yes` and `Two.no` include the generated
  positive head and the infinite writing negative. In the diagnostic,
  flipping the actual Queue tap at contact removes the marked parse
  and preserves both rhythms forever on a positive. Reversing the
  input of a negative induces both breaks. Ordinary runs use no edits.

The tests add no data or control cells to the constructions in
[Sound](COMPASS_BELL_SEVEN_SOUND.md), [Current](COMPASS_BELL_SEVEN_SOUND_CURRENT.md)
and [Envelope](COMPASS_BELL_SEVEN_SOUND_ENVELOPE.md). Their source
restrictions still apply. In particular the Tide rows use a prepared
candidate time and the general Envelope construction takes certified
opposite histories. A continuously sensitive oscillator by itself
does not produce a universal tag-to-oscillator compiler.

## Replay

```sh
python compass_bell_aperture_seven_sound_two.py 2
python compass_bell_aperture_seven_sound_two.py 2 --guard 1
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_two.py'
```

The first command reads the actual guard from time zero and reports
4497, 4509, 4510, 4594, 4595 and 4595. The second sees no report
during the replay. Additional tests exhaust the small cones and vary
the eastern suffix at synthetic Shell contacts. Lean handles the
large complete installations and the infinite negative guarantees.
