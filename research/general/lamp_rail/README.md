# An XOR write behind every low return

A row of Rule 30 can generate a bit at one site, use it in an instruction
and return the resulting bit to the original register. In the eight-tick
clock this happens before every low return after initialization. A fixed
test on six cells identifies the beginning of the XOR operation without
examining either input. A separate stationary detector reads the result.

On the remote layout the result detector is the same 23-cell word as in
[the remote gate](../lamp_relay/README.md). Every hit, including the first,
has this provenance. A true input produces arbitrarily late pairs of
successive passes with opposite outcomes. A false input never produces
a hit. The computation runs unedited. Changes described below are
diagnostic comparisons performed on separate copies.

## What to look for

Write a row at a pass boundary as `u`. Sites 1 and 2 hold the same
register bit `q`. On each ordinary tick, read sites −6, −5, −4 and 2, 3, 4
in increasing order within each triple. An opening occurs when the second
triple is `000` and the first triple is one of these three strings.

| First triple | Phase within pass | Mask for B = 0 | Mask for B = 1 |
| --- | ---: | ---: | ---: |
| 001 | 1 | 0x0000 | 0x4647 |
| 010 | 3 | 0x222a | 0xa8a8 |
| 100 | 5 | 0x4444 | 0x5757 |

The phase is read from the row. There is at most one opening per pass.
Every enabled short pass has one. So does every pass followed by a low
return, even if the earlier pass was a recovery. For these passes, a
second description of the date uses just the two bits `u[3]` and
`u[4] OR u[5]`. Two ones give phase 1, two zeros phase 3, and unequal
bits phase 5.

At the opening, read A at site 1 and B at site 5. Site 1 still held
`q` one tick earlier. Now `A = 1 − q`. The surrounding zeros give the
following exact path, directly from `left XOR (center OR right)`.

| Relative to opening | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| 0 | A | 0 | 0 | 0 | B |
| 1 | | A | 0 | B | |
| 2 | | | A XOR B | | |

The four opening cells 6 through 9 form a little-endian address. Let
`D` be the bit of the indicated mask at that address. If site 3 holds
`C` two ticks after the opening, the decision is `D AND C`. This formula
holds for all eight independent settings of A, B and C, with the address
and the opening test unchanged. On the actual orbit, `C = A XOR B`.

## The physical return

Times in this table start at the pass boundary, not at the opening.

| Tick | Both outcomes | Decision 0 | Decision 1 |
| ---: | --- | --- | --- |
| 7 | Sites 0 through 2 read 001 | | |
| 8 | Both register copies high | Literal absent | Literal present |
| 9 | An enabled NAND instruction | | |
| 15 | | Sites 0 through 2 read 001 | Sites 0 through 2 read 000 |
| 16 | | Copies 11 | Copies 00 |
| 17 | | Next instruction | No instruction |
| 25 | | | Next instruction after recovery |

The fixed literal at tick 8 is `10111111011101010111001` on sites −17
through 5. Whenever it fires, `B = q`, `D = 1` and site 3 has just gone
from zero to one in the XOR calculation. Restoring A to its previous
value, or reversing only B, makes the two inputs equal and suppresses the
hit. On the first of those changed paths, writing one back to site 3 at
the meeting restores the hit. With B fixed at its real value, the
response is exactly C regardless of the chosen A. All eight comparisons
keep the same intermediate high gate and the enabled instruction.

For example, start the clock with the positive word 3, just two ones and
then zeros. The first two openings are at ticks 3 and 11. Both have
`A = 0`, `B = 1`, and the same phase. The address changes from 0 to 7,
so the same XOR result first passes without a literal and then produces
one at tick 16. The register returns high at 16 and low at 24. The
instruction starts at 17, skips 25 and resumes at 33.

## Scope of the proofs

[The Lean root](../../../Rule30/LampRailResult.lean) imports the local
calculation, the recurrence proof and the remote layout.

* `LampRail.recognized` recovers the correct phase and register change
  from a six-cell opening anywhere on a ready orbit.
* `LampRail.allHits` characterizes every `000` after tick 7.
  `Decision.values`, `Decision.mediate`, `Decision.changed` and
  `Gate.literal` give the path and the diagnostic responses.
* `LampRail.pairs` finds consecutive passages starting within 175 passes
  of any given boundary. `Pair.different` proves that at least one of
  the three phase cells, B, or the four address cells has changed. The
  first input falls from one to zero in both passes. `Pair.timing` and
  `Pair.opposite` give the opposite returns and literal readings.
* On every compiled two-input truth table at distance parameter `n`,
  `provenance` covers every literal, starting no earlier than
  `4271 + 70 n`. For any tick `r`, put `d = max(r, 4263 + 70 n)`.
  `listening` gives a hit in `[r, d+1208)` exactly for true inputs.
  `consecutive` gives a pair beginning in `[r, d+1408)` under the same
  condition. These statements apply to the same orbit with any finite
  payload.

The remote answer is a two-input truth table. The later changes of
control and register are generated by Rule 30. These results do not
supply a universal memory interface or prove that arbitrary archived
data can be read back into the register.

## Replay

From the repository root run

```sh
python -m research.general.lamp_rail.lamp_rail --exhaustive
python -m research.general.lamp_rail.lamp_rail --remote 0 6 1 0
python -m unittest tests.python.general.test_lamp_rail
```

The exhaustive test finds 2,304 openings among the 3,072 legal 13-bit
prefixes. Of these, 619 produce lows. It separately checks the eight
comparisons on all 128 choices of sites 6 through 12 at each phase.
The physical replay observes every tick and checks the gaps between
instructions. The column headed `Literal` gives the tick of the test.
`Low` equals one on a hit.
