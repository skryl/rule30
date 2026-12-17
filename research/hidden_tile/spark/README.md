# One start gate activates a tape, a growing register and a fixed alarm

Install two input bits A and B and any finite payload w of length m.
Use one ordinary Rule 30 evolution. On input 11, Rule 30 copies each
payload bit twice, creates indefinitely many changing register digits
and produces a seven-cell alarm. Each other input makes the entire
row translate to the east, repeating in that frame every
17 ticks. Those runs stay silent forever.

The detector checks **1100110 at sites 2 through 8** on the current
row. Its first hit on 11 is at tick **917 + 68m**. The detector
needs no date, counter or history. The computation here has a simple
limitation. A and B determine whether the alarm fires, and the payload
length sets its delay. Replacing the payload by a different word of
the same length never changes the verdict.

[Finite input and detector](../../../Rule30/HiddenSparkCode.lean) ·
[First hit](../../../Rule30/HiddenSparkFirst.lean) ·
[Transfers before the hit](../../../Rule30/HiddenSparkResult.lean) ·
[Replay](hidden_tile_spark.py)

## Follow a run

```sh
python3 -m research hidden_tile_spark 10110 --digits 4
python3 -m research hidden_tile_spark 10110 --flip
python3 -m research hidden_tile_spark 10110 --flip --wait 1
python3 -m unittest tests.python.hidden_tile.test_hidden_tile_spark
lake build Rule30.HiddenSparkResult
```

| A B | XOR at tick 9 | AND at tick 13 | Payload pairs | First alarm |
| --- | ---: | ---: | --- | ---: |
| 00 | 0 | 0 | 00 00 00 00 00 | Never |
| 01 | 1 | 0 | 00 00 00 00 00 | Never |
| 10 | 1 | 0 | 00 00 00 00 00 | Never |
| 11 | 0 | 1 | 11 00 11 11 00 | 1,257 |

The two arithmetic results occupy the same physical site, 138 + 10m.
On 11, symbol n has its first copy at tick 143 + 68n, site
125 + 10m − 10n, and its second ten ticks later, three sites west.
Replacing the first copy with c in a diagnostic run makes the second
copy equal to the symbol AND c. The [transfer proof](../../../Rule30/HiddenTileRelayPulse.lean)
applies on every pass. All installed symbols are read before the first
alarm. Zero symbols continue after the finite word.

The first four register digits in this example start at sites 172,
171, 168 and 167. At tick t add t to each of these positions. Every
68 ticks their values are

```text
0110 1101 0010 1011 0101 1111 0001 1000
0111 1100 0011 1010 0100 1110 0000 1001
```

These sixteen words then recur. The moving positions are only
used to describe the register. They play no role in the detector.

## Installation and launch

Use the two [26-cell tiles](../relay/README.md). The patch starts
at −68m, ends at 10m + 155 and has 156 + 78m sites. Both exterior
periods are the zero tile. Starting at 10m and reading west, a
payload symbol b occupies three tiles. Their labels in increasing
site order are 0, b, b. Immediately east of the payload are six
zero tiles. Relative to their start, complement sites 128 and 129
for A and sites 135, 138 and 139 for B. The two sets are disjoint.

At tick two the values of A produce rows differing at **only one
site**, 131 + 10m. The cell there holds the complement of A. For
B = 1, reversing it changes one whole future into the other.
[The single-site proof](../../../Rule30/HiddenSparkGate.lean)
rules out another copy carrying A separately into the launch.

[The launch calculation](../../../Rule30/HiddenSparkLaunch.lean)
reaches the verified tape at tick 119 when both inputs are high.
A front crosses each group of three tiles in 68 ticks, moving ten
physical sites west. The [arrival argument](../../../Rule30/HiddenSparkWindow.lean)
checks every possible earlier contact against known bits of the
front. For the other three inputs a 17-step calculation restores
the complete original row translated east by 17. All these arguments
allow an arbitrary stream of payload symbols.

One can wait for 170n ticks on input 01 and then reverse the same
generated cell two ticks later, now 170n sites farther east. The
[delayed comparison](../../../Rule30/HiddenSparkSwitch.lean)
gives an exact first hit at tick 917 + 68m + 1,326n on that copy.
This comparison introduces an external change. It is separate from
the four ordinary runs.

## Why growth is unbounded

Use coordinates moving one cell east per tick. For every digit
index i compare two rows separated by p = 68 × 2^i ticks. The east
tail returns. The moving front always changes a particular cell
farther west, so a return of the entire row is impossible. The
[rightmost difference](../../../Rule30/HiddenSparkMemory.lean)
therefore exists. This position is digit i.

Left permutivity preserves this rightmost difference in the moving
frame at every later tick. Thus the digit complements after p ticks,
and everything to its east already repeats. Doubling p restores this
digit and forces the next difference strictly farther west. No width
parameter occurs in the initial row.

The [digit theorem](../../../Rule30/HiddenSparkDigits.lean) shows
that every finite binary pattern recurs on these raw digits. It also
gives a time when changing a single digit changes an update two
positions west and changes the future value of that digit forever.
For m ≥ 2^n, every pattern on the first n digits occurs even before
the first detector hit.

On this input family, a detector hit is equivalent to the presence
of the unbounded register. Both are consequences of activation. The
proof does not show that a program uses that register to decide
whether to terminate. A universal source and that causal connection
remain open.
