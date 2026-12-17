# Two trits from four literal input cells

Choose the program once. Change just four cells of its initial row to
select any X and Y in {0, 1, 2}. The same four offsets on a **moving**
packet recover both answers after every instruction. The initial data
can be set without running the program or computing the first packet.

| Input | Low bit | High bit |
| --- | ---: | ---: |
| X | 2 | 5 |
| Y | 7 | 4 |

Sites 0 through 12 start with the little-endian bits of 4936, with the
four literals inserted. The next 22 sites are blank. The
[loader](../../../Rule30/TwoNinePort.lean) uses three 19-bit commands and takes
39 ticks. [Common cells](../../../Rule30/TwoNinePortRun.lean) proves that
all other sites agree across the nine inputs, including the western
program. From then on read the four bits at offsets 4, 5, 8 and 9
from the origins below. The [packet table](../nine/README.md) decodes them.
For labels 0 through 8 respectively, X + 3Y is 2, 5, 7, 4, 0, 3, 1, 8, 6.

## Two clocks

The following formulas give the date and origin after n instructions,
including n = 0 immediately after loading.

| Program | Date | Origin |
| --- | ---: | ---: |
| [Thirteen operations on either register](../../../Rule30/TwoNinePortProgram.lean) | 39 + 559n | −18 − 258n |
| [Any map on the nine pairs](../../../Rule30/TwoNinePortTable.lean) | 39 + 5,031n | −18 − 2,322n |

Both proofs cover **every** n on the same installed row. An arbitrary
instruction stream can require infinite western data. For any eventually
periodic program, [Port.encoded](../../../Rule30/TwoNinePortPeriod.lean) gives
a finite encoding with a common pair of periodic tails for all nine
inputs. The tails can depend on the program. The two results
`Fast.finite` and `Port.finite` read the trajectory of this encoding.

## Replay a transfer

```sh
python3 -m research two_nine_port 2 0 move move branch swap inc.Y
python3 -m unittest tests.python.two.test_two_nine_port
lake build Rule30.TwoNinePortTable Rule30.TwoNinePortProgram
```

| Tick | Origin | Instruction | X | Y |
| ---: | ---: | --- | ---: | ---: |
| 39 | −18 | load | 2 | 0 |
| 598 | −276 | move | 1 | 1 |
| 1,157 | −534 | move | 0 | 2 |
| 1,716 | −792 | branch | 0 | 0 |
| 2,275 | −1,050 | swap | 0 | 0 |
| 2,834 | −1,308 | inc.Y | 0 | 1 |

Here [branch](../nine_pair/README.md) increments Y if X is zero. At tick
1,716 the increment wraps from 2 to 0. The replay installs just the
finite prefix needed through the final read, evolves a single ordinary
light cone and checks the entire packet at each boundary.

This is finite-state computation. The address of the next instruction
is set by the tape. The packet can change either trit based on both
values but cannot yet fetch an arbitrary next address or extend the
registers without bound.
