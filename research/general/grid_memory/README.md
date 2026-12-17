# One fixed test for two interleaved records

Suppose the data are promised to be one of two distinct binary words. Can one common set of literal switches make Rule 30 emit a specified bit on each word? On the [three-tick gate chain](../grid_product/README.md), the answer is yes at arbitrarily large sizes. The receiver samples site 1 once. The switches depend on the pair of records and the two requested answers. They are identical on both runs.

## An example

Use the distance-zero [GridWire packet](../grid_wire/README.md) with initial triple `110`. Follow it by a zero, then alternate a data bit and a switch bit. Close with a common final bit. Take the two possible data words to be `00` and `11`. These settings produce all four answer pairs at site 1 on tick 15.

| Switch word | Final bit | Answer for 00 | Answer for 11 |
| --- | --- | --- | --- |
| 01 | 0 | 0 | 0 |
| 00 | 0 | 0 | 1 |
| 00 | 1 | 1 | 0 |
| 01 | 1 | 1 | 1 |

The first generated result is at tick 9, the next at 12 and the tested result at 15. The orbit needs no edits.

## How the single test works

Let $P=2^{2k+4}$ and use $n=P/2-6$ data digits. The same layout works for any fixed initial triple. Read the result of operation $(P-10)/3$ at tick $P-1$, numbering the incoming Peres result zero. Any shorter pair of words can be padded to this common length.

Suppose digit $i$ is the first difference, counting from zero. Leave the switches before it untouched. Vary the $n-i$ switches that follow it over all assignments, using the same settings for both records. Across these assignments, take the XOR of the output disagreements. The [arrival calculation](../../../Rule30/GridMemoryArrival.lean) gives the Pascal entry $\binom{P-1}{n-i}$ modulo two even if later data digits differ as well. Every entry of this Pascal row is odd.

There are thus an odd number of disagreements among an even number of assignments. Some settings give equal outputs, and others give opposite outputs. Choose one setting with the requested relation. Flipping the common final bit reverses both outputs because its first arrival is exactly at the read tick. [The selection proof](../../../Rule30/GridMemoryChoose.lean) needs no parity calculation from the physical listener. The [replay](grid_memory.py) searches for a suitable assignment offline, which can take exponential time.

## What else can be read?

A second test samples a **decision** on the same chain. Take $P-6$ data bits and interleave them with an independent switch word. The ordinary physical operation at tick $2P-2$ either uses or ignores its incoming result. Every pair of distinct data strings gives different decisions for some common switch setting. At $P=16$, all 1,024 ten-bit data strings give different response tables on the 1,024 switch assignments in the replay.

Any encoder that summarizes only the data before seeing the switches therefore needs at least $2^{P-6}$ distinct values for the second task. The analogous count for the single raw bit is $2^n$. The switches occur **between** the digits. This is a communication bound for two independent inputs. The [earlier contiguous-prefix bound](../grid_product/MEMORY.md) answers a different question about how much memory is required after a block of consecutive digits.

The formal proof covers [placement of the switches](../../../Rule30/GridMemoryInterleave.lean), [the one-cell comparison](../../../Rule30/GridMemoryRead.lean), [the decision in a working gate](../../../Rule30/GridMemoryGate.lean), [the counts](../../../Rule30/GridMemoryWidth.lean) and [the dates](../../../Rule30/GridMemorySchedule.lean). It does not establish an arbitrary classifier on larger record sets, a self-timed halt signal or a universal program.

```sh
python -m research.general.grid_memory.grid_memory
python -m unittest discover -s tests/python/general -p test_grid_memory.py -v
lake build Rule30.GridMemorySchedule
```

The [tests](../../../tests/python/general/test_grid_memory.py) include every two-record task on two-bit words and exact comparisons with the raw decision on longer words.
