# A five-state program with one-bit instructions

An unedited Rule 30 orbit can execute arbitrary sequences of two
permutations on a live register. Together they generate all 120
permutations of five states. One control bit chooses the instruction.
Three raw sites on one row tell you the resulting state. One of them
is high exactly in state 4.

The entire register is generated from the previous register and the
instruction. The same instruction tape works for all five inputs.
A single-bit change to a generated site always changes the next state.
All these claims hold at prescribed dates on moving sites. Looking at
the right time and place still requires an external clock. A fixed
physical halt detector and unbounded writable memory remain open.

## The machine

Number rays westward, so ray i lies at site t−i on tick t.
Start the initial register at ray 0. Each step advances 36 rays.
At step j the register occupies offsets 0 through 35 from ray 36j.
The next instruction occupies offsets 36 through 71. Its control bit
is at offset 38.

| Current state | Raw sites 4, 15, 16 | Control 0 | Control 1 | State seen if site 16 is flipped |
| --- | --- | --- | --- | --- |
| 0 | 100 | 2 | 1 | 1 |
| 1 | 000 | 3 | 0 | 4 |
| 2 | 101 | 4 | 4 | 3 |
| 3 | 001 | 1 | 2 | 2 |
| 4 | 111 | 0 | 3 | 1 |

The last column is a diagnostic on a separate copy. The next instruction
acts on the replacement state there. The ordinary row receives no edits.
Both instructions are injective, so the next result always differs after
this flip. Changing the instruction bit alone also works. The two
instructions agree in state 2.

At tick 2^(36j+72)−3j all those offsets are visible on one physical row.
The same row at the next prescribed tick shows the next state.
[Physical](../../../Rule30/BobbinRelayRailPhysical.lean) proves the
monitor and both interventions. The diagnostic claims refer to the
next prescribed reading. A later intervention can be tested over
a longer finite interval using a larger return.

## Why the register can repeat

Use the [inverse scans](RECURSION.md) to describe what happens at these
forward return dates. A single instruction now uses three scan depths.
Record their incoming carries at the beginning of the instruction.
Write cold as 0, warm as 1 and hot as 2. For the five states the
incoming triples are 002, 020, 202, 212 and 221.

Read a 36-bit instruction from the low bit first. Its value is
0xe8652ca63 or 0xe8652ca67. Every entering state produces the same
outgoing triple 210. The third scan leaves a complete raw register.

| State | 36-bit register |
| --- | --- |
| 0 | 0x1801e03b2 |
| 1 | 0x1801e03c4 |
| 2 | 0x17fc72e90 |
| 3 | 0x17fc7304e |
| 4 | 0x1801df41f or 0x1801df5fb |

Every such register sends the correct entering triple into the next
instruction for **all 27 possible triples arriving from older cells**.
This independence explains why the construction can run forever and
why this register retains only five logical states.

The next instruction must be intact after all three scans.
[Core](../../../Rule30/BobbinRelayRailCore.lean) supplies an inverse
of each scan with prescribed entering carry. Take the desired future
stock, apply the inverses for cold, warm and hot in that order and
prepend the instruction. The construction only needs a finite number
of these operations for each bit in the initial tape.

* [Five](../../../Rule30/BobbinRelayRailFive.lean) verifies the finite tables.
* [Stock](../../../Rule30/BobbinRelayRailStock.lean) proves that changing
  the first k instructions changes only the first 42k initial stock rays.
  Programs with a repeating tail have an ultimately periodic stock.
* [Run](../../../Rule30/BobbinRelayRailRun.lean) composes any number of
  steps. The only initial data-dependent region is the first register.

## Computational power

[Permute](../../../Rule30/BobbinRelayRailPermute.lean) gives the
kernel-checked code for every permutation. Eight instructions suffice.
Two equal-length examples are 00110011 for the identity and 01100011
for increment modulo five. To choose between these, use
`0 b 1 (1−b) 0 0 1 1`. This example uses two complementary copies
of b. The instruction stream is supplied at initialization.
Barrington's width-five branching programs are relevant for bounded
Boolean computation. A way to fetch and reuse a growing memory would
be needed for the universality goal.

## Reproduce

```sh
lake build Rule30.BobbinRelayRailPermute
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail
python -m research.bobbin.relay.bobbin_relay_rail --long
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail.py
```

The script regenerates the 120-entry certificate and replays two steps
directly with the ordinary forward runner. A short eight-cell starter
supplies the desired initial triple. The dates below are finite
shortcuts verified by direct replay, separate from the general proof.
In each experiment T is the first reading and 2T is the second.
Only a finite prefix is needed because all observed rays depend
exclusively on the rays to their east and themselves.

| Replay | Starter | Program | T | Ordinary | Flip state contact at T | Flip instruction contact at T |
| --- | --- | --- | --- | --- | --- | --- |
| Short | 0x57 | 00 | 65,533 | 0, 2 | 0, 3 | 0, 1 |
| Long | 0x31 | 01 | 4,194,301 | 3, 2 | 3, 4 | 3, 1 |

The two generated registers start at rays 8 and 44. The short replay
uses another distinguishing triple at offsets 0, 1 and 4. The long
replay uses the table above. Both use offset 16 for the state flip
and offset 38 for the instruction flip. Neither diagnostic supplies
the rest of the register.

The [growing history](HISTORY.md) uses this register to write pairs of
running parities and replay their local gates.
