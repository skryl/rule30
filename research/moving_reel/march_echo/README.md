# Repeated recovery after both queue slots are cleared

Two ordinary Rule 30 runs initially differ at site **11** alone.
They load that bit as the second input of the [two-place queue](../march_fifo/README.md).
The program then shifts in zero eleven times. Both visible slots
are zero after the second shift.

The old bit survives. The two resulting records agree on their first
**137 cells**. A single physical reader returns the bit from the
record and reloads the same queue. It does so again on each later
round, with no change to the reader or the surrounding program.

```text
   0b → b0 → 00 → 00 → … → 00
   ↑                        │
   └── read the old bit ────┘
```

[Echo.repeated](../../../Rule30/MovingReelMarchEchoReport.lean) proves that
the cell at site −40−673n at tick 104+1573n equals the initial bit
for every n ≥ 0. Observing these cells plays no role in execution.

## One round

Times and positions below are relative to the start of a round.

| Tick | Origin | Event |
| ---: | ---: | --- |
| 0 | 0 | Initial input or a complete reload from the prior round |
| 52 | −26 | Two KEEP passes finish loading 0b |
| 104 | −52 | The tail appears at offset 12 |
| 312 | −156 | Both slots are zero |
| 1482 | −741 | The eleventh shift ends with the old bit in the archive |
| 1573 | −673 | The scanner has returned a 96-cell input to the same program |

[Echo.readings](../../../Rule30/MovingReelMarchEchoHistory.lean) checks the
pair and its ordered readout for all eleven gates, including the
nine gates after both slots become zero. Every update is the
ordinary gate (x,y) → (y,0).

[The strip certificates](../../../Rule30/MovingReelMarchEchoBook.lean)
give two 255-cell records. The [checker](../../../Rule30/MovingReelMarchEchoStrip.lean)
admits arbitrary neighbors beyond its eastern boundary. The records
match through offset 136 and differ at 137. At that moment their
entire western fields also match.

## How one reader works every time

The scanner moves one cell east per tick. At its advancing edge
only two quantities from the payload can affect the western side.
They are the next bit and its OR with the following bit. They agree
between the two records for all 91 scan ticks. The [same inverse
construction](../../../Rule30/MovingReelMarchEchoRay.lean) therefore prepares
both western fields. At the end of the scan the first exposed
payload bit differs. A 23-cell prefix places this bit at offset
23 of the next input.

The scanner returns 96 known cells. Combined with the [restored
western field](../../../Rule30/MovingReelMarchEchoLoop.lean), these suffice
to regenerate the entire required 255-cell record after the next
eleven zero shifts. Each round shifts 673 cells west. The program
is installed once between an eventually periodic western pattern
and a blank east. Both inputs share the same backgrounds.

## Causal test

In a separate diagnostic, toggle only the generated cell at archive
offset 137, site −604−673n at tick 1482+1573n. Leave the remaining
record and the reader untouched. [The changed record](../../../Rule30/MovingReelMarchEchoFlip.lean)
enters the other branch. [Echo.diagnostic](../../../Rule30/MovingReelMarchEchoReport.lean)
proves that this reverses **every later tail reading**, for either
starting value and at any round.

The repeated recovery concerns one archived bit in a fixed program.
It does not yet provide an arbitrary collection of independently
writable records or a retrieval triggered by a computed instruction.

```sh
lake build Rule30.MovingReelMarchEchoReport
python3 -m research moving_reel_march_echo 0 3
python3 -m research moving_reel_march_echo 1 4 --edit 1
python3 -m unittest discover -s tests -p test_moving_reel_march_echo.py
```

The replay count changes only the sampled time span. The optional
edit index is counted from zero.
