# Span

A 28-cell patch on the period-143 Flare wall combines a single literal
input change, a generated Queue mark and an arbitrarily long westward
return. The wall has no inverse strip. The fixed window at sites
−2 through 1 is tested for `0011` at **every tick**.

## Installation

Let `a = 9 + 13n` for any natural `n`. At site `a` put the low bit of
the following integer. Subsequent bits occupy consecutive increasing
sites. The eastern continuation is zero, and the cell at `a−1−j` is
`Flare.bit (46−j)` for all natural `j`.

| Input | 28 bits, hexadecimal | Marked launch | First alarm |
|---|---|---|---|
| `01` | `0xd936c78` | none | never |
| `11` | `0xdb36c78` | tick 786 | `7597 + 26n` |

The rows differ exactly at `a+21`. This is tap 1 on both rows, and
its value is the first tape bit. Tap 4 is at `a+14` or `a+16`,
respectively, with value one in both cases. Both patches have the
same raw table bit and clock period two. The program is
`(1, ε, ε)`, with mark phase 2. The moving reader is supplied the
lengths `[1,0,0]`, phase and starting age. The ages are 53 and 55,
respectively. These choices are explicit parts of the interpretation.
There are no clock pulses or external updates to the physical row.

| Input | Launch times and tapes |
|---|---|
| `01` | tick 0 with `01`, tick 6 with `1`, tick 22 with the empty tape |
| `11` | tick 0 with `11`, tick 770 with `11`, tick 786 with `1` |

The first command on `11` removes an original one and appends a new
one. The second removes the remaining original one and appends
nothing. The third head is the new one. It appears at tap 7, a moving
coordinate `a+10` and hence physical site `a+796` at tick 786. Its
calibrated polarity is zero.

## Consequence of a one-cell change

In a separate diagnostic run, flip the live head at tick 786 on
`11`. At that instant the edited row admits no marked parse for the
same reader. Its first alarm is now `9709 + 26n` from the original
start, a delay of 2112 ticks. All earlier detector ticks are excluded
in both runs. The direct installation gives sensitivity of **arrival
time** to the generated symbol. The negative input enters a permanent
shield already at tick 9. Consequently the pair alone does not
establish that the generated contact decides the eventual outcome.

The direct proof checks 688 complete waits at the 11-tick port before
release. The diagnostic follows the same initial 71 waits, switches
the bit five ticks into the next wait, finishes that wait, and checks
808 further waits. It then uses the same westward flight theorem. The
clock calculation and the port calculation concern the same initial
row. Neither the detector nor the port uses the reader's addresses.

## Optional receiver with a common deadline

A second installation uses the existing Loom Feed controller. It
places the sender for `n = 2` another 265122 cells to the east. A
common inverse strip supplies a **scheduled** receiver. The single
differing initial cell is now at 265178 and the physical generated
head at 265953. Through tick 7633 the sender's sites from 8 eastward
are translated copies of the unprepared sender. At that tick the ten
cells starting at translated site 8 have packed value 49 for the
positive case and 429 for both the negative and the diagnostic.

With no extra register operations, the ordinary positive alarm occurs
first at tick 537893. Both the negative input and the changed head
give **permanent silence**. The changed-head theorem starts at the
intervention. The earlier positive trajectory is already alarm-free.
For arbitrary inserted switch operations, the ordinary and edited
cases follow the register law in `Feed.verdict` and
`Feed.alternative`. In particular the edit and the ordinary negative
have the same eventual verdict for every such program. This receiver
uses one fixed deadline and one common lower preparation for both
inputs.

The two `correct` theorems apply to the specified pair, with
positive-duration simulation via `Couple.Answer`. The empty input
also gives a silent encoding. Each encoder examines only the leading
bit. Correctness on general tapes, unboundedly many source commands,
and a self-timed perpetual register are outside these results.
Increasing `n` translates the sender and increases flight distance.
The source launch stays at tick 786.

## Check

The seven modules are `Rule30.CompassQueueFlareSpan` followed by
the suffixes `Signal`, `Read`, `Feed`, `FeedResult`, `FeedRead`
and `Code`. The last imports the others. In the namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span` see
`turned`, `secondTap`, `exhausted`, `firstRead`, `secondRead`,
`finalRead`, `actual`, `disarmed`, `control`, `correct` and
`Feed.returnAndVeto`.

```sh
lake build Rule30.CompassQueueFlareSpanCode
python -m unittest discover -s tests -p test_compass_queue_flare_span.py
python -m research compass_queue_flare_span --station 19
python -m research compass_queue_flare_span --prepared
```

The optional last command also checks the prepared orbit up to
tick 537925, clipping only outside the detector cone. The fast
orbit executable is useful for this longer run. Absence in a finite
replay is a consistency check. The Lean proofs establish permanent
silence.
