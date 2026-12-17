# Reading the whole sequence of writes at one time

The [routed tape](../routed_tape/README.md) writes one pair every 28 ticks.
With extra space between its commands, **one row of the orbit shows
all the original destination pairs at once. A second row, 23 ticks
later, shows every updated pair at once.** Three ticks after that,
each receiver shows the XOR of its two outputs.

A single source bit can affect every output in that common row.
Choose each preload to be `(A,1)` with a fresh arbitrary A at each
address. Run the machine twice, changing only the initial cell at
site 4. All preloads agree between the runs. At every addressed
output at least one of the two cells differs.

The spacing is enormous. The computations at those addresses
began at different times. The late observations align their
returns on the same rays. No signal has to traverse the full
distance between addresses in 23 ticks.

## The schedule

Label a ray by y = site − tick. Number the addresses from zero.
Let k(0) = 0. After address i, advance the round count by

    e(i) = 6 + 42 (k(i) + 1)
    d(i) = 2^(2 e(i))
    k(i+1) = k(i) + d(i).

For each initialized pair, insert d(i) − 1 copies of the command
`11` immediately after it. Address i occupies six rays starting
at −42 (k(i) + 1). Even between the first and second addresses
there are 2⁹⁶ rounds. A direct replay is impractical.

For a tape of m pairs and any n ≥ m − 1, let t = 28 k(n).

| Tick | Six-cell packet at every address |
| --- | --- |
| t + 5 | Original pair A and B in `A111B1` |
| t + 28 | Updated pair C and D in `C111D1` |
| t + 31 | First ray holds C XOR D |

These outputs agree with a pass of the unpadded tape. The complete
input pair can be recovered from the output and the incoming pair,
so the second snapshot alone and the initial source bits suffice
to recover all the inputs.

## Why the timing works

A pair influences the next command through three cases. A zero
high bit makes the low bit irrelevant. A one high bit permits
either low value. On these three cases, command `11` acts by a
three-cycle. Because d(i) is 1 modulo 3, all the extra commands
together preserve the case seen by the next addressed gate.

Meanwhile the finite right prefix reaching the six rays of
address i repeats every 2^e(i) ticks. The difference between
its original round time and any later sweep time is a multiple
of that period. Only the earlier observations need to wait for
returns. The last address can be sampled on its first visit.

## Growing snapshots without changing the seed

For the [repeating switch](../target_switch/README.md), start once with
both source bits 1. Use the same address schedule. At sweep n
there are n + 1 disjoint packets preloaded with `11`. The next
snapshot shows the pairs `01`, `10`, `11`, `01`, `10`, `11`,
and so on, in address order. The last round still has the entire
infinite program to its left. No new input cells are needed to
sample more addresses.

The growing run always generates the same cycle. The array of
independent preloads still needs finite initialization. In both
layouts later sweeps recover earlier observations. A mechanism
for turning one whole output row into the next sweep's new input
row remains open.

| Lean file | Result |
| --- | --- |
| [BankSpacing](../../../Rule30/Crossing/BankSpacing.lean) | Padding preserves the state used by each addressed gate |
| [BankSnapshot](../../../Rule30/Crossing/BankSnapshot.lean) | Concurrent preloads, writes and subsequent reads |
| [BankGrowth](../../../Rule30/Crossing/BankGrowth.lean) | One fixed seed and an unbounded set of addresses |
| [BankContrast](../../../Rule30/Crossing/BankContrast.lean) | One source cell affects every written pair |

```sh
lake build Rule30.Crossing.BankContrast
```
