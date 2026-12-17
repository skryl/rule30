# Cyclic Boolean programs on a growing Rule 30 register

A fixed ultimately periodic controller executes any one nonempty cyclic list of
eight instructions. Each instruction takes 272 ticks. Its inputs are
the preceding result p and a data bit q from the evolving row at site 7.
The result of each gate determines whether the next selective gate
can use its data. The entire computation is ordinary Rule 30.

For one program consisting of repeated implication, **one growing
register has 40 sites that can each change the first report to a
different consecutive time**. The input has no occupied site above 11.
After 15 instructions the selected sites range from 42 to 2701. The
comparison for each site clears just that site once. The comparison
runs are separate, and no such change occurs on the ordinary run.

The results establish a finite set of direct returns to a fixed gate
and an infinite sequence of direct links at increasing addresses. We
do not have a proof that the fixed gate uses arbitrarily distant
storage on one orbit, or a reduction from a universal program.

## Replay

```sh
python3 -m research quad_command imply keep invert nand --word 19 --rounds 12
python3 -m research quad_command --lag ordinary
python3 -m research quad_command --lag 39
python3 -m research quad_command --check
```

For the general replay, the default prior is 1. The low bit of the
nonnegative word occupies site 7. The check compares full Rule 30
rows with a packed recurrence and tests all sixteen instruction and
prior detectors at every tick of the short examples. It also checks
all forty delay comparisons.

## One instruction

At the start, sites 1 to 5 are zero, site 6 holds the complement of
p, and site 7 is q. The sites above 7 can be arbitrary. At tick 8,
site 1 is the result. At tick 272 the next instruction starts with
the five zeros restored and site 6 holding the complement of that
result. The whole right side continues to evolve.

| Python name | Lean name | Result |
| --- | --- | --- |
| clear | clear | 0 |
| erase | erase | p AND NOT q |
| and | both | p AND q |
| keep | keep | p |
| invert | invert | NOT p |
| nand | nand | NOT (p AND q) |
| imply | imply | NOT p OR q |
| set | set | 1 |

The four selective operations are erase, and, nand and imply. Each
uses q exactly when p is 1. Even if only the previous raw result at
site 1 is replaced, 264 ticks later its complement appears at site 6.
The next gate uses the actual new data on the resulting row. Thus the
choice of whether data matters is controlled by the previous result
even when collateral changes affect that data.

**The inputs are correlated after the first visit.** When p is zero,
q is then always zero. On the three remaining pairs, erase is XOR,
and copies q, nand complements q, and imply tests equality. All four
input pairs remain available at initialization or under a diagnostic
replacement of site 7. The implication example below visits all three
ordinary pairs.

Keep and invert can carry an edited result indefinitely, with no
further changes. A sequence of these gates followed by a selective
operation delivers the change to the next data enable. Carrying only
one bit this way is a finite-state operation.

## Two exact watches

The existing [27-site detector](../station/README.md) at sites −25 through
1 fires at ticks 272n + 8 precisely on true gate results. For a chosen
opcode and either prior bit there is also one 40-site detector at
sites −33 through 6. This one fires precisely at ticks 272n with that
opcode and that prior. For example, one can wait indefinitely for a
zero prior at just one designated opcode. Every occurrence forces the
ordinary phase marker eight ticks later, which rules out false reports
between instructions.

For each choice of program and prior, all finite data words share the
same fixed infinite backgrounds. The left controller is ultimately
periodic, and the right background is zero. The current program
position, the bit and the whole register form a machine with a
Lean-verified simulation and stopping test.

## Forty selectable delays

Use one repeated imply instruction, prior 1 and word 19. At tick zero
the packed word starting at site 1 is 1216. The first 88 values of
q are ones. The next q is zero and the first zero prior is observed
at tick 24208, exactly 89 instructions after the start.

At tick 4080, just before instruction 15, the rightmost one is at
site 4091. The following sites all hold ones. Index them from 0.

```text
  42    65    96   122   152   214   256   278   435   510
 558   594   771   835   880   917   939  1085  1113  1136
1187  1211  1290  1329  1366  1396  1427  1472  1536  1577
1620  1789  1883  1911  2057  2088  2113  2141  2186  2701
```

Clear only address i on this list, with 0 ≤ i < 40. At the next
i + 1 data observations, counting the current one, both copies
give one. At instruction 16 + i the changed copy reads zero at
site 7 while the ordinary copy reads one. The two gate results at
site 1 differ eight ticks later. The first zero prior on the changed
copy appears at tick 272(17 + i). For i = 39 this is tick 15232.

The counting starts at zero. The tests do not claim that arbitrary
subsets of the forty cells store forty independently writable bits.

## Increasing addresses

For repeated implication, choose r = word + 7 and use offsets

```text
D(n) = 2 ^ (r + 272(2n + 2) + 514)
```

At tick 272n + D(n), sites D(n) + 6 and D(n) + 7 hold the same
operands as sites 6 and 7 at tick 272n. One of every two consecutive
visits accepts data. At each accepting visit, changing only the data
at D(n) + 7 reverses the local gate eight ticks later. It also
reverses the incoming bit at site D(n+1) + 6 on the next visit,
changing whether that gate can use site D(n+1) + 7. No intermediate
edits are needed. The last statement compares the effects of the two
possible data values at the receiver. It need not reverse the next
ordinary output, since the other input there can also change.

## Longer numerical test

```sh
c++ -O3 -std=c++20 -march=native quad_command_scan.cpp -o scan
./scan
```

On the same word 19 with no edits, 16,384 iterations give 1,748
zeros among the data bits and 874 among the results. All 16,129
overlapping windows of length 256 are distinct within each stream.
This rules out a deterministic generator with fewer than 16,129
states for that finite trace. The longer test is numerical, outside
the Lean certificate. A later periodic regime remains possible.

## Lean entry points

Import `Rule30.Quad.CommandLagTrace`, `Rule30.Quad.CommandRepeated`
and `Rule30.Quad.CommandRoute`. The names below are under
`Rule30.Quad.Command`.

| Result | Meaning |
| --- | --- |
| `Program.periodic`, `computer` | Cyclic program, gate and actual return bit |
| `Read.direct`, `adaptive`, `repeated` | Earlier result enables a later physical input |
| `whole`, `growing`, `Input.formula` | Full growing word and packed replay |
| `reports`, `timed` | Exact times of both watches |
| `simulation`, `correct`, `encoded` | Fixed backgrounds and exact halting equivalence |
| `correlated`, `after` | Postinitial operand restriction |
| `Route.selects`, `Route.cyclic` | A bit survives keep and invert instructions |
| `Lag.ordinary`, `Lag.disturbed`, `Lag.delayed` | Exactly forty selectable earlier delays |
| `Rise.actual`, `Rise.indefinitely` | Later data enables at increasing sites |
