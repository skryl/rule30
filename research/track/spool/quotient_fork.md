# A fresh data cell and a generated instruction selector

`Fork.values` certifies an arbitrary finite list of two-input Boolean
instructions on an ordinary Rule 30 run. Each instruction consumes a
generated control bit and one independent operand. It can choose any
of the four unary operations on its operand when control is zero, and
any of the four when control is one. All 16 truth tables use the same
timing. Every result is a single cell, and it becomes the control bit
of the following instruction.

This adds a kind of input that the [periodic chain](quotient_chain.md)
lacks. The user can choose a different operand for **each** visit. The
cost is an initial preparation sized for the number of visits. The
periodic chain still has the separate advantage of an infinite runtime
from a fixed finite preparation.

## A four-way physical branch

The gate is visited at time `t` and physical site `j`. Its two inputs
are `q = x(t,j)` and `b = x(t,j−19)`. The incoming lane encodes the
previous answer. At this instant, changing just the cell at `j−19`
switches the prepared section between the two possible data values.
All other cells, including every cell of the remaining program, are
identical under this test.

| q | b | Arrival offset at entry | Octave index after 879 ticks | Offset in the outgoing lane |
|---|---|-------------------------|------------------------------|-----------------------------|
| 0 | 0 | 0  | 1 | 26 |
| 0 | 1 | 0  | 0 | 0 |
| 1 | 0 | 42 | 3 | 60 |
| 1 | 1 | 42 | 2 | 34 |

The four outgoing arrivals are distinct. The section delivers them
at `j−315` under the usual Octave convention, which allows an arrival
to complete after handoff. All four leave the same western continuation.
Thus the following compiled function can use *both* inputs. The branch
search used a bit-packed AVX-512 Rule 30 runner, then replayed the four
selected paths with conservative unknown eastern boundaries. Lean checks
the certificates using the kernel.

| Age relative to visit | Site | Operation |
|----------------------:|------|-----------|
| 0 | `j`, `j−19` | Generated control and independently prepared operand |
| 879 | `j−315` | Transfer four possible arrivals to the truth table |
| 427119 | `j−147195` | Complete the 120-operation compiler |
| 427182 | `j−147199` | Read the one-bit answer |
| 442224 | `j−152388` | Receive exactly this answer as the next control |

A one-cell intervention at age 427182 inverts the following control
while preserving the complete later instruction and data stream.
`Fork.alternate` and `Fork.toggled` prove that the following operations
and final fixed detector then use the altered decision. These edits test
causality. The unmodified computation uses Rule 30 alone.

## An actual conditional skip

`Fork.outputs` starts with the [two divide attempts](quotient.md). They
generate the control bit `r` equal to one when the initial marker count
has a nonzero remainder modulo four. For two fresh bits `a,b`, the first
instruction computes `r XOR a`. If this is one, the second instruction
copies `b`. Otherwise it ignores `b` and emits zero. This is a conditional
data operation. Both branches take the same time and visit both sections.

`Fork.chooses` proves that the stationary detector fires precisely at
the common terminal date and only when the copy branch ran with `b=1`.
`Fork.flipped` proves that changing just the first generated answer
reverses which branch executes. In particular, with `b=1` exactly one
of the two runs triggers the detector.

## Scope and reproducibility

The original row has an alternating western background and all zeros
to the east. `Fork.outside` gives bounds depending only on the lengths of
the upstream program and the decision list. Preparing a cell to have
the desired value at its visit can require changing **multiple** sites
in the initial row. The one-site independence theorem applies at the
visit. Only one bit carries forward between instructions, and the
unread operand supply has finite length. A growing FIFO of generated
appendants and an unbounded cyclic tag simulation remain open.

The Lean modules are in `Rule30/TrackSpoolQuotientFieldFork*.lean`.
Regenerate the local path certificates and test all truth tables with

```sh
python -m research.track.spool.quotient_fork
python -m unittest tests.python.track.test_track_spool_quotient_fork
```
