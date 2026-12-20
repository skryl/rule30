# A live divide-by-two instruction and a six-state register

The input is a [Flow](TWENTY_THREE_LOGIC_FLOW.md) count `i` from 0 through 5, with its control low. A single Rule 30 evolution gives the quotient `i//2` as the new count and the remainder `i%2` as the new control. Both outputs enter later instructions on the same orbit. The control does not have to be read outside the automaton.

| Incoming count | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Quotient | 0 | 0 | 1 | 1 | 2 | 2 |
| Intermediate pair | 00 | 01 | 10 | 01 | 00 | 11 |
| Remainder | 0 | 1 | 0 | 1 | 0 | 1 |
| Rotation with literal 0 | 0 | 3 | 1 | 4 | 2 | 5 |
| Rotation with literal 1 | 3 | 0 | 4 | 1 | 5 | 2 |

## Read the orbit

Run `python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_half`. This uses the native bit-parallel backend when available. Each printed pair is the pulse count and control at a fixed cut. The final zero report is one physical cell.

For an incoming count 3 and literal 1 the orbit produces `(1,1)`, `(1,0)`, `(1,0)`, `(1,0)`. For the same count and literal 0 the second pair is `(2,1)`, followed by `(3,1)` and `(4,0)`. Flipping one initial bit selects whether to add three pulses.

The finite seed is zero outside `[−16536−56i,0]`. Its only dependence on the literal is the unsigned input at `−1587−56i`. At tick **11,329** the cell at `−5207−56i` reports whether the rotated count is zero. The count itself is encoded by a different prefix for each `i`. The theorem for the operating instruction allows any incoming live count in range and arbitrary continuation stock.

## Construction

1. A 96-ray entry changes the initial marker to the longer one used in the [aligned zero test](TWENTY_THREE_LOGIC_ALIGNED.md) in 60 ticks.
2. An 82-ray active word `0x3166d311a134103c87a` in low-bit-first order produces an 83-tick common preamble followed by six different traces. Eleven A tiles convert the traces to the quotient and the intermediate pair above. This takes 239 ticks and 332 rays from the original cut.
3. A 254-ray projection keeps the second bit of the pair. At 407 ticks and 586 rays the machine can apply any legal Flow instruction to the quotient and remainder.
4. Three successive instructions add the XOR of the remainder and a supplied literal to the count, once per instruction. The last clears the control. The net result is `i//2 + 3*((i%2) XOR b)`. With two instructions and `i<4`, this is instead a two-bit swap with an optional flip of the high bit.

The first literal uses a one-tick change of the starting row. The inverse history through the active word and the following preparation becomes exactly twelve Q periods with their first tick removed. Starting one tick into that preparation leaves one unsigned input site. The proof covers this particular timing. Additional rotations at later cuts have the same arithmetic theorem with precomputed stock. Independent single-site inputs for a long series of rotations would require a further timing and stock argument.

## Four fixed commands suffice for every six-state transition

A second path uses both intermediate bits. Each command adds an offset selected by the *live* pair, then returns to low control. The offset tables are in pair order 00, 01, 10, 11.

| Command | Offsets | Output on states 012345 |
| --- | --- | --- |
| right | 0303 | 031425 |
| flip | 3030 | 304152 |
| mix | 3012 | 302154 |
| merge | 3011 | 302153 |

Each command takes 4,043 ticks and 6,148 rays. The first three generate every permutation. A rank-five merge allows a program to identify states as well. To realize any function `f`, first collapse each class of equal outputs to one representative. Then place the distinct representatives at the required outputs by swaps. The Lean compiler uses six 12-command collapses and six 9-command swaps, including padded identities. Every one of the **46,656** functions on six labels therefore has an implementation in 509,418 ticks and 774,648 rays with a prescribed continuation. This finite-state result leaves unbounded memory and an intrinsic halt mechanism open.

## Checks

The Lean modules start with `Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalf`. In namespace `Flow.Half`, the main theorems are `divide`, `run`, `dispatch`, `swap`, `turn`, `literal`, `rotateLive`, `Demo.clipped`, `Demo.pin`, `Demo.physical` and `Six.table`.

Run `python -m unittest discover -s tests/python/bobbin -p '*logic_flow_half.py'` to replay the four- and six-state rotations and all generator cases. A separate closure test computes the full finite transformation monoid from the four six-entry maps.
