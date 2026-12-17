# Fixed Bobbin alarm for every tape with at most two ones

The five rules are `10000, 00100, 01000, 0, 00110`. Allow **any
finite binary input with zero, one or two ones**. Leading, internal
and trailing zero runs have no length limit. After initialization,
Rule 30 alone evolves the row. Site 2 displays consecutive zeros if
and only if the tag system empties.

[Two.result](../../../Rule30/FlareBobbinTwoResult.lean) proves agreement
between actual cyclic tag exhaustion, the [moving FIFO parser](../bobbin/README.md)
and the stationary alarm. The parser still requires external
calibration and launch dates. The alarm observes site 2 every tick
with no access to the parser.

## What the installer reads

Set q to the raw tape length modulo five. Record the positions of
the ones in FIFO order, reduced modulo five, counting from zero.
There are 5 × (1 + 5 + 25) = **155 different initial FIFOs**.
Two ones at distinct tape positions can have the same residue and
still occupy separate slots.

Choose a = 9 + 13n. Use the ordinary Flare background west of a
and zeros above a fixed support. The table gives offsets from a.
For each present one, set exactly one cell in the corresponding
bank. The five offsets within a bank are indexed by residue 0
through 4. A missing one leaves that bank blank. The pointer column
identifies q by a separate high in the support.

| q | Support, packed low end first | Pointer | First bank | Second bank |
| --- | --- | ---: | --- | --- |
| 0 | 2⁸⁴ + `0x107ad99e78` | 84 | 48,44,49,39,38 | 40,41,43,37,42 |
| 1 | `0x98c80026fad99e78` | 63 | 39,40,48,38,36 | 43,47,50,44,35 |
| 2 | 2⁸⁶ + `0x107ad99e78` | 86 | 50,40,37,42,43 | 51,44,45,48,41 |
| 3 | 2⁸⁷ + `0x873ad99e78` | 87 | 41,38,43,45,44 | 42,36,31,48,40 |
| 4 | 2⁸⁸ + `0x107ad99e78` | 88 | 48,40,41,37,43 | 44,50,51,45,49 |

The supports and wiring were found by searching for a circuit
that realizes the finite truth table. The [installer](../../../Rule30/FlareBobbinTwoLayout.lean)
only copies these input fields. It does not evaluate the table,
run the source or install a halt bit. [Two.different](../../../Rule30/FlareBobbinTwoPins.lean)
proves that all 155 boards are distinct. At fixed q, changing one
slot leaves the entire other bank alone. The input restriction is
essential. No claim is made for a third initial one.

## How the result is checked

On the source side, each generation processes all one positions in
the starting queue. [Two.classified](../../../Rule30/FlareBobbinTwoAnswer.lean)
checks each case after at most 21 generations. At that point the FIFO
has emptied, repeated within two generations, or entered a closed
family. At q = 4 with no residue 3, each remaining residue writes at
least one new residue, none equal to 3. Such a nonempty state lives
forever, including cases with unbounded growth.

On the physical side all 155 boards build an upper receiver at a+13
on tick 29. The [signal proof](../../../Rule30/FlareBobbinTwoSignal.lean)
uses the entire evolving upper word to certify every wait until
the first release or the onset of permanent shielding.

| Initial FIFO | Upper receiver | First site-2 `00` ends, n = 0 |
| --- | ---: | ---: |
| 94 nonhalting cases | Shielded by tick 38 | Never |
| 56 exhausting cases | 60 | 116 |
| q = 1, [1,1] | 148 | 204 |
| q = 1, [1,2] | 170 | 226 |
| q = 1, [1,3] | 247 | 303 |
| q = 1, [3] | 302 | 358 |
| q = 1, [1] | 1292 | 1348 |

Increasing n adds 26n to the last column, with the detector still
at site 2. The replay checks both catches, the site-2 heartbeat
and the spatial word `0011` one tick later.

**This is a finite classifier.** In particular, its answer can
precede the corresponding empty moving visit. The design has no
unbounded input storage or general runtime sender. The static
support choice depends only on the initial length residue.
Inputs with extra groups of five zeros in corresponding gaps share
their FIFO and their board.

## Replay

```sh
python3 -m research flare_bobbin_two --all
python3 -m research flare_bobbin_two 010000
python3 -m research flare_bobbin_two 001000 --station 13 --backend python
python3 -m unittest discover -s tests -p test_flare_bobbin_two.py
lake build Rule30.FlareBobbinTwoResult
```

The native runner uses AVX acceleration when available. The script
compares each exact light cone with an independent source execution.
The proof of infinite silence comes from Lean.
