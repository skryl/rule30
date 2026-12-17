# A generated last read at different switches on one pulse path

The [veto corridor](../corridor/README.md) can carry actual final reads
of a three-phase cyclic queue. A stationary detector samples site zero
on every ordinary tick from initialization. Its vertical word **000**
occurs exactly when the source empties. Every timing word of the same
length gives a different final launch tick, different physical veto
site and different first alarm tick on the emptying inputs. The
number of possible dates is unbounded across this family.

All runs use the same program `(001, 010, ε)`, period-533 western
background, blank eastern background and 1,066-tick moving strobe.
The detector itself needs no strobe. The signal is an incoming packet.
The generated cell can veto it. This arrangement still prepares a
window for one known command index at each size. The verdict on this
family is a simple test of independent persistence bits. Autonomous
emission on an unknown stopping generation remains open.

## What the queue writes

Take any two finite binary words x and y, of lengths n and r. Use x for
the timing of earlier writes and y for persistence. The original tape
contains the following triples in order.

| Part | Triples | Result after the first pass |
| --- | --- | --- |
| Each 0 in x | `100 000` | One `001` written early |
| Each 1 in x | `000 100` | One `001` written late |
| Padding | p+1 copies of `100` | p+1 copies of `001` |
| Each 0 in y | `000` | Nothing |
| Each 1 in y | `010` | One `010` |

The first pass writes exactly n+p+1 decoy triples and then one
persistent triple per high in y. Each generated `001` is read and
deleted. Each `010` writes itself again. The last decoy ends with
a generated one read at command `K = 9n + 6p + 3r + 5`, counting
from zero. The remaining tape there is precisely this one followed
by the persistent triples. It empties at K+1 if y is all low. Every
other input continues productive moves forever. Some earlier reads
also see a one in that phase. The theorem uses actual exhaustion.

## Placement and timing

Write `u = Σ x[i] 64^i` with the first digit at index zero. For fixed
n and r, prepare **one** reference row. The time of the packet in
that row uses the all-low reference and an interval large enough for
every timing word. The padding is `p = 5017 + 1066(1 + 28 · 64^n)`.
This loose bound ensures enough different stations can be reached by
the same raw ray. The input encoding only needs the following changes.

1. Translate the row east by `533u` cells, preserving the background.
2. Write each bit y[j] literally to site `533j + 7`. All assignments
   are allowed simultaneously. No test for an all-zero word enters
   the encoder.

Any high persistence pin closes a lock. The receiver then stays
on its normal clock forever. The moving queue still runs, and all
these pins are below the ray used for command K. With all pins low,
the actual alarm on the translated row ends `1677u` ticks later
than on the reference. In contrast the last generated read occurs
`14924u` ticks earlier. Its physical position is `14391u` cells
farther west. These are different meetings with the approaching
packet path, even relative to the translated pulse origin.

On a separate diagnostic copy, clear the actual generated head
cell at K. This erases every high parse at that phase and eliminates
every future stationary alarm. The veto works by making the
intact station impervious to the incoming packet. The packet was
already scheduled and the high persistence alternatives already
had a lower lock. This causal check therefore does not show that
the moving queue emits a packet in response to exhaustion.

## Verification

[Drain](../../../Rule30/QueueDialDrain.lean) proves both generations and
the productive loop. [Dates](../../../Rule30/QueueDialDrainDates.lean)
puts the genuine launches inside the interval.
[Board](../../../Rule30/QueueDialDrainBoard.lean) proves translation,
independent pin placement and tap preservation.
[Code](../../../Rule30/QueueDialDrainCode.lean) extracts both controls from
the literal initial tape and supplies the finite patch.
[Signal](../../../Rule30/QueueDialDrainSignal.lean) proves the actual moves,
alarm equivalence and veto. [Result](../../../Rule30/QueueDialDrainResult.lean)
proves that the dates and stations differ.

```sh
lake build Rule30.QueueDialDrainResult
python3 -m research queue_dial_drain
python3 -m unittest discover -s tests -p 'test_queue_dial*.py'
```

The default source replay uses 35,932 real writes before the first
decoy is read. Its last launch tick has 215,617 binary digits.
The Python tests also enumerate smaller sources with shortened
padding. The related Corridor replay checks the local physical
responses. Lean handles the large physical times and all infinite
claims.
