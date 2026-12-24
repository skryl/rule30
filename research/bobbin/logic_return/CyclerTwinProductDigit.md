# Arbitrary affine updates selected by a live low digit

One five-rule source register now supports **any nonnegative integer slope
and offset on each of three branches**. A single copy of the arithmetic
script serves all three branches. Its contents depend on the pending
program alone. The [earlier Trio call](Trio.md) supported products of
powers of two, three and five, with a separate erasure option.

Each high label is the command position of a one modulo five. Write
`U = 0013223`, install `U` repeated `N` times followed by the controller
and start the rear cursor at zero. The input contains one copy of the
table, independent of `N`. For each supported residue choose any
nonnegative pair `(aᵣ,zᵣ)`.

```text
N = 5x+r      r = 1, 3 or 4
                     │
                     ▼
      Select the delays and offset for r
      Keep x as plain unary 4s or erase it for aᵣ = 0
                     │
                     ▼
      Apply the common arithmetic script
                     │
                     ▼
N′ = aᵣ x + zᵣ        U repeated N′ times, rear 0
```

The full count is available to the next instruction in the original
format. No claim is made for a call whose input ends in 0 or 2 modulo five.

## A live result changes the next operation

Install two copies of the same table.

| Low digit | Operation on the quotient x |
|---|---|
| 1 | Reset to 4 |
| 3 | Multiply by 7 and add 1 |
| 4 | Multiply by 11 and add 3 |

Both input families start with digit 3. After the first call the new digit
selects either reset or a second multiplication. The formulas hold for
every natural `j`.

| Input | First result | Next digit | Second result | Total sweeps |
|---|---|---|---|---:|
| 25j + 3 | 35j + 1 | 1 | 4 | 544 |
| 25j + 23 | 35j + 29 | 4 | 77j + 58 | 694 |

A fixed final [Trio decision](../../../Rule30/BobbinLogicTailTrioEnd.lean)
can consume the last digit. With the test for digit 4, every input
`25j+3` drains and every input `125j+23` stays live forever. The second
family uses multiples of five for the previous table's parameter so the
last digit is always 3. Both assertions cover all binary command dates.
The decision uses ordinary queue evolution.

## How the shared word works

The [first 98 sweeps](../../../Rule30/BobbinLogicReturnCyclerTwinProductDigit.lean)
use the Trio divider. Each group of five copies of U leaves one high 2.
The selected route converts each 2 to a 4 or erases it under slope zero.
Two menus supply the selected offset and timing words. Between them is
one shared packet sequence. Each encoded high uses four copies of packet
0, two of packet 2 and one each of packets 3, 4 and 5. Only their order
changes. Each of the three phase histories reads exactly the same symbol
and retains its phase history.

The [suffix controller](../../../Rule30/BobbinLogicReturnCyclerTwinProductTail.lean)
places the quotient ahead of the [multiply-add script](CyclerTwinProduct.md).
Let `k = max(aᵣ−1,0)`. After `15k+9` further sweeps, each remaining 4 has
gained `5k+3` ones. The selected offset already occupies `5zᵣ` ones.
The last 120 sweeps merge the two counts, divide by five and restore U.
A complete call takes `227+15k` sweeps. The queue itself selects the duration.

The [program proof](../../../Rule30/BobbinLogicReturnCyclerTwinProductProgram.lean)
identifies each supported checkpoint, all subsequent sweeps and eventual
exhaustion on the original binary source. The compiler receives no branch
history or run time.

## Limitation

The [size proof](../../../Rule30/BobbinLogicReturnCyclerTwinProductCost.lean)
shows that each common packet occupies exactly 2,404 high slots. The
installed control for a continuation V has strictly more than `2404 |V|`
high slots. Thus no finite V is its own compiled control, and the initial
cost of this compiler grows exponentially with the number of calls.
Alternative controllers and meetings after partial sweeps remain open.
These are five-rule source calculations. They establish neither a
self-renewing program nor a physical Rule 30 simulation of a universal
machine.

## Independent replay

The [Python compiler](bobbin_logic_return_cycler_twin_product_digit.py)
writes a graph of binary strings. Each node is a bit, the empty string
or a concatenation of two earlier strings. The
[native runner](twin_product_replay.cpp) pops every old bit once per
sweep and applies the five literal appendants. Identical strings entered
at the same phase share work. The runner never receives an arithmetic
instruction, expected value or chosen branch.

A short run exercises the reset branch. The tests also check every shared
packet on each route and compare the emitted binary slots directly.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/twin_product_replay.cpp -o /tmp/product
mod=research.bobbin.logic_return.bobbin_logic_return_cycler_twin_product_digit
python3 -m "$mod" 6 --dump | /tmp/product
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_logic_return_cycler_twin_product_digit.py'
lake build Rule30.BobbinLogicReturnCyclerTwinProductCost
```

For a register observation the compiler supplies only the measurement
sweep in addition to the binary queue. Omitting `--dump` uses the Python
binary sweep implementation. The postscript is `023`. All these examples
finish at rear zero with the stated number of copies of U followed by
that postscript.

| Input | Calls | Initial bits | Sweeps | Binary commands | Final count |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 239,719,903,350 | 317 | 686,658,842,990 | 1 |
| 6 | 1 | 239,719,903,455 | 227 | 719,252,738,735 | 4 |
| 9 | 1 | 239,719,903,560 | 377 | 593,215,513,045 | 14 |
| 3 | 2 | 78,375,224,100,736,870 | 544 | 231,195,671,781,407,565 | 4 |
| 23 | 2 | 78,375,224,100,737,570 | 694 | 231,195,545,745,254,105 | 58 |

The next commands opt into longer runs. Terminal mode installs the final
decision instead of a postscript and supplies **no measurement sweep**.
The runner continues until the binary queue empties or a single high
at phase zero with rear zero guarantees a permanent fixed state.
Use the proven input families for terminal mode. An unsupported queue
may run indefinitely. The native counts are checked 128-bit integers.

```sh
python3 -m "$mod" 23 --calls 2 --dump | /tmp/product
python3 -m "$mod" 3 --terminal | /tmp/product
python3 -m "$mod" 23 --terminal | /tmp/product
```

With no observation sweep supplied, the native runner returned the
following outcomes for the two copies of the table and the terminal test.

| Input | Initial bits | Sweeps | Binary commands | Observed state |
|---:|---:|---:|---:|---|
| 3 | 571,899,048,114,675,070,310 | 643 | 1,687,020,526,995,542,565,635 | Empty binary queue |
| 23 | 571,899,048,114,675,071,010 | 792 | 1,687,019,526,440,655,319,060 | One high 0 at rear 0 |
