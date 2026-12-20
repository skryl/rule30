# A ten-low boundary port

**Status.** The five-rule FIFO with one additional rear operation supports
an arbitrary number of successive divisions by five. A finite test reports
the first input to the divider with nonzero remainder. The test uses one
head command and current finite control. The rear operation and its live
wires remain open in ordinary Rule 30. This is a conditional interface
for the universality search.

## What changes at the source

As usual, the five phases rotate after each command. A high command emits
the ordinary phase-dependent offspring. The additional operation applies
only to the tenth successive low after a high. At that command the machine
emits a short run of lows and advances a second, nine-position control.
Longer low runs give no further emissions until the next high.

The low counter starts saturated at ten. The control starts at index zero.
The repeated packet of the input has one high in each five-bit slot,
with offsets `1 1 2 3 2 2`. Load N copies followed by fourteen lows.

| Control index | High labels in one group | Offspring bits | Cursor entering offspring | Lows added | Next cursor |
|---:|---:|---:|---:|---:|---:|
| 0 | 30 | 130 | 4 | 10 | 4 |
| 1 | 25 | 105 | 4 | 12 | 1 |
| 2 | 25 | 125 | 1 | 10 | 1 |
| 3 | 30 | 90 | 1 | 14 | 0 |
| 4 | 20 | 80 | 0 | 10 | 0 |
| 5 | 20 | 80 | 0 | 11 | 1 |
| 6 | 19 | 75 | 1 | 10 | 1 |
| 7 | 15 | 55 | 1 | 11 | 2 |
| 8 | 11 | 35 | 2 | 12 | 4 |

One group initially contains five packets. Each ordinary group preserves
the cursor, so concatenating any number of groups repeats the offspring
word without changing its alignment. The largest interior zero run in
these repeated words is eight, counting runs across joins. The appended
lows are enough for exactly one insertion event per generation. Every
old command after the event is low, so its insertion lands at the end of
the offspring. The tick rule itself has no access to generation length.

After nine generations each group has become one packet of six high
labels with cursor four. The initial raw slot layout need not be
recreated. The high labels and the delimiter suffice for the next pass.

For the **unmodified** five-rule source on 5m packets, the first two
offspring generations have the right high labels. Their write cursor
after the second generation is four, where the divider requires one.
Consequently the first high of the third generation has label one,
where the divider requires three. The raw third offspring words still
agree before padding. The incorrect alignment changes their descendants.

## A single command can report the first remainder

With N = 5^k m and m positive and coprime to five, the first report occurs
after 9k+2 generations plus two individual commands. Use this predicate
on every command.

```text
head is high AND zero counter is saturated AND control index = 2
             AND current source phase is different from 1
```

The phase on that command is (1+m) mod 5. The proof excludes every earlier
command. The device needs no outside count of generations or packets.
For example, the augmented queue on 625 packets first reports at command
140102, phase two, after 38 insertions. The predicate is local to the
extended FIFO. A fixed-site Rule 30 alarm still needs a physical connection.

## Interface to the two-bit meter

Each legal signed meter command translates the count and permutes the
two auxiliary bits. Any fixed sequence of such keys is injective on
its legal inputs. A direct representation of age with one distinct
complete meter state per age cannot implement the high-command reset
with a fixed key sequence.

Instead carry the number of highs among the ten preceding commands.
With current bit b and the outgoing ten-command-old bit a, install a
key that updates the count by b−a. Only three records are needed.
Subtraction is legal because a departing high is included in the count.

* Before the key, the raw zero probe reports that the counter is saturated.
* After the key, the departing bit AND the new raw zero probe reports
  exactly the first tenth consecutive low.

The probe is a single Rule 30 cell at relative tick 15 and ray n+10.
Successive key cuts are separated by 1,212 ticks and 1,854 rays. The
conditional port theorem derives both probe values and the first report
from the initial meter state and the wire contract. Its hypotheses still
require a delayed copy of the command, the two bits selecting the proper
meter stock at each cut, the rear insertion gate, and a control update.
A finite prewritten stock for a known input word tests the physical meter
alone. It does not supply those live wires.

## Reproduction

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary 625
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary 1 --meter
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_boundary.py
```

The second command runs an ordinary Rule 30 orbit with meter records for
the 44 known input bits. The delayed-bit gate fires at offset 37.
The longer queue replay compares a saturating latch against rolling
Hamming weight. Neither execution preloads the number of divisions.

| Lean module | Main statements |
|---|---|
| [Boundary](../../../Rule30/BobbinLogicTailBoundary.lean) | Single-head tick, bounded control, exact one-shot release |
| [Clock](../../../Rule30/BobbinLogicTailBoundaryClock.lean) | `population` for all positive populations and all division depths |
| [Read](../../../Rule30/BobbinLogicTailBoundaryRead.lean) | `valuation` and silence at every earlier tick |
| [Gap](../../../Rule30/BobbinLogicTailBoundaryGap.lean) | `needed` for each residue correction and `difference` for ordinary Bobbin |
| [Meter](../../../Rule30/BobbinLogicTailBoundaryMeter.lean) | `lock` for legal key sequences, `contact` for the rolling window |
| [Port](../../../Rule30/BobbinLogicTailBoundaryPort.lean) | `Supply.raw` and `first` under the explicit connection contract |
