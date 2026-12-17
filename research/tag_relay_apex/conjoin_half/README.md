# Bobbin writes a half-adder result and uses both bits

[Conjoin](../conjoin/README.md) puts the two bits of Bobbin input
`010a0000b` at sites 110 and 111 on one common background. The ordinary
trajectory also computes a half-adder. Its two outputs govern consecutive
queue operations with different appendant lengths. All times below count
from this same input row, with Bobbin commands numbered from zero.

| Tick | Sites in increasing order | Actual cells |
|---:|---:|---|
| 169582 | 153,154 | sum, carry |
| 288134 | 76,77 | sum, carry |
| 288137 | 75,76 | sum, carry |
| 304940 | 137 | sum is the command 17 head |
| 322170 | 165 | carry is the command 18 head |
| 376109 | −884 | carry is the command 22 empty signal |

The sum bit is `a XOR b`, the carry is `a AND b`. A high head appends
`01000` at command 17 and `0` at command 18. The same eight physical cells
that include each head decode its complete FIFO using that command's
dictionary.

| Inputs | Sum, carry | FIFO at 17 | FIFO at 18 | FIFO at 19 |
|---|---|---|---|---|
| 00 | 00 | 0000100 | 000100 | 00100 |
| 10 or 01 | 10 | 100 | 0001000 | 001000 |
| 11 | 01 | 0100 | 100 | 000 |

## Causal comparisons

At tick 288134 clear the single high in a nonzero result. For sum clear
site 76. For carry clear site 77. Either change gives the first row of
the table, suppressing the corresponding append. More generally all nine
source and destination combinations work. Set site 76 to the desired sum,
clear site 77 unless a carry is requested, then if needed raise site 76
at tick 288137 to supply the requested carry. Leave every other cell
alone. Requesting the actual answer leaves the trajectory entirely
unchanged. The same procedure selects the entire command 17 queue, so a
comparison can alter existing queue data as well as the next head.

The western continuation remains identical in every case. There is no
reloading of the controller, retiming, or resetting the east. The original
ten-command cycle takes over at tick 288298. The unclocked alarm after
command 20 begins firing at command 22 exactly for the selected carry.
The construction covers three output classes of this bounded family of
Bobbin queues. It does not implement arbitrary-width addition or an
unbounded FIFO.

## Checking

In namespace `Rule30.TagRelay.Apex.Conjoin.Half`, the Lean entry points
are in `Rule30/TagRelayApexConjoinHalfRun.lean`. Theorems `physical`,
`early`, `computed` and `socket_read` cover the ordinary row and finite
encoding. Theorems `clear`, `restored`, `heads`, `queues`, `future`,
`output` and `alarm` cover interventions and recovery. The preceding
modules check the six-cell endings first through tick 112 of the
landing and then from tick 115 to 260. The two checks use 239 and 233
reliable cells at their respective cuts. Each admits arbitrary material
beyond the certified prefix. The 145 final boundary pairs match the
original western history in every case.

With the normal fast replay binaries built, run

```sh
python3 -m research tag_relay_apex_conjoin_half
python3 -m research tag_relay_apex_conjoin_half 01 --target 2
python3 -m unittest discover -s tests -p test_tag_relay_apex_conjoin_half.py
```

The target is the arithmetic value 0, 1 or 2. Replay starts from the
original input, with optional changes only at the stated generated
cells. The second pair reported by the script includes the optional
change at that instant. Later samples come directly from Rule 30.
