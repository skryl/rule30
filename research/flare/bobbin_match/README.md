# Two packets compare unbounded Bobbin operands

Give the five [Bobbin rules](../../forward_loom_bobbin/fifo/README.md) two
independently selected [depth words](../../forward_loom_bobbin/depth/README.md).
The tag program empties exactly when the depths agree. On one
corresponding Rule 30 orbit **the first 00 at site 2 occurs exactly
in that case**. A first packet misses and a second one gets through.
The oscillator remains intact forever when the depths differ.

The operands have no upper bound. A finite-state reader of the
**original serial tape** cannot solve even this restricted problem.
The physical encoder gives each operand its own spatial track.
The tracks share an origin, so equal lengths put two marks in the
same Flare period. Reading the already aligned tracks is a much
simpler task. This is a positional comparison. It does not yield
a physical empty-queue trigger for arbitrary Bobbin programs.

## Source tape

Start each operand at `3333`. Apply 3 → 333033 and 0 → 0 twice
per depth unit. Translate each 3 to `00010` and each 0 to `10000`.
The raw tape is the left operand, one blank `00000` block, then
the right operand. The blank consumes five commands, writes
nothing and leaves the phase unchanged. [Match.idle](../../../Rule30/FlareBobbinMatch.lean)
proves the exact one-position FIFO is unchanged by this separator.

Let L and R count the five-bit groups in the two operands. At depth i
the count is 5^(2i+1) − 1. Hence equality of depths and equality
of group counts coincide. [Match.outcome](../../../Rule30/FlareBobbinMatch.lean)
uses the original tag comparison to establish exhaustion for this
padded input.

## Independent addresses

The [installer](../../../Rule30/FlareBobbinMatchLayout.lean) scans groups
on either side of the first blank block. It never parses a depth,
compares the two group counts, runs Bobbin or sets a verdict bit.

1. Put the ordinary Flare field west of site 9. Starting at 9, use
   L+R+1 full periods of 143 sites each.
2. The left operand toggles site 9 + 143L + 14.
3. The right operand toggles offsets 11, 12, 18 and 23 from
   site 9 + 143R. These sites are disjoint from every possible
   left address, even on equal inputs.
4. Copy the complete raw tape immediately after the periods. Use
   zeros farther east. [Match.literal](../../../Rule30/FlareBobbinMatchLayout.lean)
   proves the copy bit for bit.

Only five bits differ from the ordinary field in the entire comparison
region. A calibrated [moving FIFO](../bobbin/README.md) can follow every
pop on the same orbit. That reader uses the input-dependent launch
age. The stationary alarm has no access to the reader. In particular,
the copy of the raw tape is outside the cone needed to decide the
receiver response. The alarm can precede a moving empty visit.

## What the clock sees

For analysis let k be the shorter group count, and a = 9 + 143k.
The encoder and detector do not compute k. This is the first
marked period. Lean checks the following for **any** continuation
east of this period.

* Only one mark present. The receiver enters its permanent
  [shield](../../../Rule30/FlareBobbinMatchGate.lean) at tick 9.
* Both marks present. The gate opens at tick 20. The complete
  [packet list](../../../Rule30/FlareBobbinMatchPair.lean) through the first
  catch consists of `111101` at a + 8 through a + 13 on ticks 61
  and 96. The first copy completes on phase 7 at tick 62 and misses.
  The next completes on phase 9 at tick 97 and trips the gate.
  The first two zeros at site 2 end on tick **127 + 286k**, exactly
  the first missing high. The first spatial `0011` follows one tick
  later at sites −2 through 1.

[Match.wire](../../../Rule30/FlareBobbinMatchResult.lean) satisfies the
[wire interface](../../forward_loom_bobbin/machine/README.md) with the proof's
entrance index 11k. The physical detector is always at site 2,
although that entrance varies with the input. [Match.nonregular](../../../Rule30/FlareBobbinMatchResult.lean)
rules out finite-state comparison on the original serial inputs.
It makes no such claim for the spatially aligned representation.

| Depths | Group counts | Source certificate at command | First 00 ends |
| --- | --- | --- | ---: |
| 0, 0 | 4, 4 | Empty at 53 | 1,271 |
| 0, 1 | 4, 124 | Permanent survival by 645 | Never |
| 1, 0 | 124, 4 | Permanent survival by 869 | Never |
| 1, 1 | 124, 124 | Empty at 1,773 | 35,591 |

## Replay

```sh
python -m research flare_bobbin_match 0 1
python -m research flare_bobbin_match 1 1
python -m unittest discover -s tests -p test_flare_bobbin_match.py
lake build Rule30.FlareBobbinMatchResult
```

The examples compare a raw tag replay with actual Rule 30 cells.
The replay checks a finite horizon. The shield proof covers the
infinite future. Group counts grow by a factor near 25 per depth
unit, so start with small operands.
