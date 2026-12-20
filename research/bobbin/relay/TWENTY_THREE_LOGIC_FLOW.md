# A live control bit and signed updates

Each instruction in `Field.Pair.Trio.Logic.Store.Flow` has two independent tables on the old control bit `a` and one new input bit `b`. The four entries in each table are ordered `00,01,10,11`. The counter is a nonnegative integer. A script is legal when it never subtracts from zero.

| Choice | Entries | Effect |
| --- | --- | --- |
| Charge | four ternary digits | digit 0 subtracts one, 1 holds, 2 adds one |
| Next control | four binary digits | selects the bit used by the next instruction |

All **1,296** combinations have the same dimensions. For example, charge `1221` and next control `1110` add the XOR of the two operands to the counter and store their NAND. Each following command consumes the physically produced bit and counter from the preceding command. Its raw stock has a single editable cell for the new operand. Neither the old control bit nor the current count needs to be supplied at later cuts.

## Physical construction

At each cut, the marker `M_a` follows `i` copies of pulse `Q`. A passive field can emit more pulses before that marker. The active traces for the four cases are certified on arbitrary continuations.

1. A fixed field hides the live bit in the marker's later trits while its visible prefix becomes `M₀`. Writing the incoming bit again leaves that same visible prefix in all four cases.
2. A common read field recovers the older bit first. A second field decodes both bits into one of four marker labels. This part costs 3,200 rays and adds 188 pulses. In particular, the newer input does not erase the older bit.
3. One 1,854-ray Meter clockwise operation adds 100 plus the chosen charge digit and changes the label to `(b,!a)`.
4. One of sixteen equal-width projectors uses 254 rays and adds 14 pulses. It undoes the label rotation when selecting the next control bit.
5. Advancing 303 pulses consumes 3,636 ordinary Rule 30 ticks and leaves the exact continuation available for the next instruction. The net change is `188 + 100 + digit + 14 − 303 = digit − 1`.

The stock can be assembled before any inputs are assigned. Each field passes a train of Q pulses without changing its raw record. Moving all reserves to the far end of the finite template makes the two-tick input alignment independent of the program's intermediate results. One site per instruction then carries an ordinary unsigned input. Repeated keys receive copies of the same Boolean assignment.

## What to sample

For `m` instructions, write `d = 1672m + 13`. The initial row has a patch of exactly `5308m + 27` positions, with zeros outside `[−3636m−13,d]`. The formulas below use zero-based instruction indexes.

| Quantity | Tick | Physical site |
| --- | ---: | ---: |
| Input of instruction j | 0 | d − 5308j − 1001 |
| Counter equals zero before instruction j | 3636j + 2269 | d − 1672j − 957 |
| Counter equals zero after the program | 3636m + 13 | 0 |

`Flow.sample` proves the intermediate reports even when only the preceding prefix is known legal. `Flow.correct` proves the final site-zero test on every legal script. `Flow.unsigned`, `Flow.wire` and `Flow.finite` certify the initial placements and exteriors. The register transfer theorem `Flow.execute` also applies to an already running machine with arbitrary incoming count and exact outgoing stock.

These are scheduled raw measurements. The zero probe does not yet steer the next control update while retaining the counter. Branching on the zero result still needs a physical feedback construction. The result alone gives neither an unbounded program interpreter nor a proof of universality.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow 1100
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_logic_flow.py'
lake build Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowBoard
```

The Python example builds one initial row, runs the available simulator and samples five sites at predetermined times. With input `1100` and initial control zero the report is `10111`. Its count and control columns come from a separate reference interpreter for comparison. The simulator receives no intermediate edits or computed control data.
