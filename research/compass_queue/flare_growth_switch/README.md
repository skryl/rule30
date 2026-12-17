# The growing four-phase program on every finite input

For the cyclic program `(101010,0100,ε,ε)`, report when phase 3
consumes a one. The empty tape is silent. Write A, B and D for the
presence of a one at a zero-based index congruent to 0, 1 and 3
modulo four. If D holds the first pass reports. Otherwise the exact
test depends on the input length n.

| n mod 4 | condition |
| --- | --- |
| 0 | A and B |
| 1 | A |
| 2 | B |
| 3 | A or B |

## Why the mixed case terminates

After one complete pass, only two kinds of packets can remain.
Each A produces 101010 and each B produces 0100. Their lengths are
even. At odd starting phases an A always marks. A B at phase 1
vanishes, while one at phase 3 creates an A.

At even starts A toggles between phases 0 and 2 and generates two
or one A packets, respectively. A B at phase 2 marks, while a B at
phase 0 makes one B. All-A tapes stay silent and can grow forever.

Suppose both kinds survive without ever marking. Rotate to the first
B by consuming the leading A packets. Each makes at least one A, so
both kinds remain. Each full pass now starts with B at phase 0 and
ends with the next B at phase 0. Therefore it consumes an even number
of A packets and creates exactly three for each pair. After k passes
the initial positive count of A would have to be divisible by 2^k.
This is impossible. The Lean argument `forced` uses the exact
single-pass count with a correction for the final phase.
`Classify.language` proves the table for every finite binary tape.

## A stationary alarm

`Wires.commands` uses one three-state transformation per bit, ordered
first by phase and then by position within each phase. Zeros apply
identity. For length divisible by four a phase-0 one sets an
intermediate flag and a phase-1 one promotes a flagged register to
reporting. In the other rows of the table the qualifying phases
directly set the reporting state. Phase 2 always applies identity.
A phase-3 one always sets the reporting state.

Each slot depends only on its bit, position and total length.
The controller does not evaluate the table on the word, simulate the
source, or use its mark time. It uses the inverse preparation in
[the three-state switch](../../forward_loom/switch/README.md), so a change to a
single command can affect multiple cells in the initial row.

`Wires.observe` locates two actual state cells after each prefix of k
commands at tick 312k. `Wires.detected`, `earliest` and `quiet` prove
that the literal 0011 at sites −2 through 1 first appears at
**21736n+16** for every positive input and never appears for any
negative input. This finite-state decision uses a different row from
[the scheduled Queue simulation](../flare_growth/README.md).
It proves an all-input alarm equivalence for this particular
unbounded-generation program.

The six Lean modules are `CompassQueueFlareGrowth` followed by
`Tokens`, `Packet`, `Mixed`, `Language`, `Wires` and `Switch`.
Try `python -m research compass_queue_flare_growth_switch 1100` to replay the
ordinary light cone. The first hit is at tick 86960.
