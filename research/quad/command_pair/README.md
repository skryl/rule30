# Two stored bits drive five gates on one Rule 30 orbit

A fixed [cyclic program](../command/README.md) reads two bits, resets
the flag twice and later combines the bits at the same physical
gate. The next four gates in the table use both the preceding
result and an operand recovered from the evolving row. Each is
sensitive to the preceding result on a different ordinary input.

Only sites **7 and 8** vary between ordinary initial rows. All four
runs use identical ultimately periodic left data and a zero right
background beyond site 62. There are no interventions on these runs.

## Replay

```sh
python3 -m research quad_command_pair 10
python3 -m research quad_command_pair 10 --mode issue
python3 -m research quad_command_pair 10 --mode storage
python3 -m research quad_command_pair 10 --cycles 3
python3 -m research quad_command_pair --check
```

The first digit is p, the second q. Start with a true flag and data
word `38548446007904456 + p + 2*q`, low bit at site 7. The program
has 71 instructions, numbered from zero. The octal digits below use
the instruction order in [the gate table](../command/README.md).

```text
67676666666666666666666344443334433363433433434334464344333434333463617
```

## First cycle

Site 1 holds p at tick 8. The set instruction at tick 272 resets the
flag. At tick 544 site 7 holds q and site 1 receives it at tick 552.
After the second reset the rightmost occupied site has moved from
62 to 1150. **At tick 1088 sites 1081 and 537 hold p and q.** Both
addresses started in the blank region. The next eighteen reads of
site 7 and answers at site 1 all equal one.

| Instruction | Read tick | Flag | Site 7 | Answer tick | Site 1 |
| ---: | ---: | --- | --- | ---: | --- |
| 22 | 5984 | 1 | p NAND q | 5992 | p NAND q |
| 36 | 9792 | p NAND q | ¬p | 9800 | p → q |
| 51 | 13872 | p → q | q | 13880 | p OR q |
| 66 | 17952 | p OR q | p | 17960 | q → p |
| 68 | 18496 | q → p | ¬q | 18504 | p NAND q |

Each row applies implication to the flag and the site 7 bit. Between
successive rows there are 13, 14, 14 and 1 instructions respectively.
They keep or invert the flag, with an even number of inversions in
each interval. An earlier answer therefore reaches the next gate
unchanged. The high register continues to evolve during every tick.

The 40-site watch at sites −33 through 6 detects erase with a zero
flag. Its only possible report in the first 19312 ticks is at tick
18768, and it reports then exactly for input 11.

## Causal checks

The same table and report hold in two separate sets of diagnostic
copies, each starting at input 11 and allowing every choice of p and q.

* In **issue** mode set site 1 to p at tick 8 and to q at tick 552.
  The second sensor still reads one at tick 544. At tick 1088 the
  rightmost difference from changing the first answer is at site
  1081, even if the second answer also changes. Holding the first
  answer fixed and changing the second gives a rightmost difference
  at site 537. Those two sites contain p and q.
* In **storage** mode set only sites 1081 and 537 at tick 1088 to p
  and q. All remaining sites retain their values from the unmodified
  11 run.

The two checks do not assume that all combinations of early and
late substitutions give the same readout.

For each link in the table, a separate check changes **only the
earlier true answer** at site 1 to zero. For links in table order
use inputs 10, 00, 01, 11 respectively. In each case the next
operand at site 7 stays zero. The changed flag reverses the next
output from zero to one. Resetting just site 6 to its ordinary value
at that launch restores the zero output. This works for the ordinary
rows as well as the two diagnostic families.

## What repeats

At tick 19312 the same controller returns, sites 1 through 6 are zero
and the flag is true. The register retains its full evolved contents.
After n cycles the rightmost one is at site 62 + 19312n. In every
cycle the first two readings are copied to site 1, all four transfers
in the table deliver the earlier answer as the receiving flag, and
the watch tests the final implication at the same relative time.
At least two of the four receivers are sensitive to their data
on every cycle. If one receiving flag is zero, its implication
forces the following flag to one.

The five identities in terms of the original p and q are proved for
the first cycle. We have no invariant ensuring that later cycles
recover designated stored operands or implement a universal machine.

## Lean entry points

Import `Rule30.Quad.CommandPairCause`. The following names are in
`Rule30.Quad.Command.Pair`.

| Theorem | Result |
| --- | --- |
| `agrees`, `uneditedRun`, `uneditedReport` | Only two input sites vary, physical values and exact first-cycle watch |
| `readings`, `records`, `replaceFirst`, `replaceBoth` | Launches, early writes, rightmost differences and isolated late writes |
| `uneditedChain`, `issuedChain`, `storedChain` | Five gates and four actual transfers in each family |
| `active`, `witnesses` | Control by a single earlier answer and restoration by the later flag |
| `report`, `readyAgain` | Full first-cycle watch and return with the complete register |
| `indefinite`, `lively` | Every cycle, growth and at least two sensitive receivers |
