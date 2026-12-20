# Four-state records with a raw zero output

A state is an integer in 0 through 3. An instruction consists of four digits. For example, `1201` maps 0 to 1, 1 to 2, 2 to 0 and 3 to 1. The program is an arbitrary finite list of these maps. Every run starts at state 0. A first constant instruction can load any initial state.

```bash
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_dfa 1111 0201 0123 0201
```

The simulator prepares a finite patch of length `30 + 1503 * number_of_maps` between two blank exteriors. It then runs ordinary Rule 30. The reader samples one cell per boundary.

| Completed instructions | Tick | Site | Zero | State for comparison |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 15 | −11 | 1 | 0 |
| 1 | 1017 | −512 | 0 | 1 |
| 2 | 2019 | −1013 | 0 | 2 |
| 3 | 3021 | −1514 | 0 | 2 |
| 4 | 4023 | −2015 | 1 | 0 |

Changing the instruction list changes the initial cells. The runner receives the patch and the number of probes. It has no table, state history or reset operation.

## Why a register with only four values?

The [signed pulse meter](TWENTY_THREE_PAIR_METER.md) stores an unbounded count. For a smaller bounded register we can handle all 256 possible updates including resets, tests, saturation and many-to-one maps. This can track a finite control predicate such as consecutive clean, aligned blocks of source commands. The [two-bit register](TWENTY_THREE_PAIR.md) is used inside each record to implement the map.

The boundary condition at ray `n` is the pulse meter with both auxiliary bits low and a count `i` between 0 and 3. Each subroutine returns the entire requested continuation at its new cut.

| Operation | Ticks | Rays | Effect |
| --- | ---: | ---: | --- |
| Read and wait | 36 | 56 | The cell on ray `n+10` after 15 ticks reports `i=0`. |
| Decode | 234 | 328 | Produce the pair 10, 01, 11 or 00 for `i=0,1,2,3` respectively. |
| Transform | 504 | 747 | Select an arbitrary pair map using one read gate and eight generators. |
| Encode | 228 | 372 | Convert 11, 00, 10 or 01 into counts 0, 1, 2 or 3 respectively. |

At boundary `j` the cut has advanced `1503*j` rays and `1002*j` ticks. Ray `n` at tick `t` is site `t−n`. Including the 16-ray launch and the offset of the read gives the exact sample `(t,x)=(15+1002*j,−11−501*j)`.

## Certificates and limits

The Lean modules have prefix `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairDfa`. The classifier proof and `Path` certify finite transfers. `Bridge` and `Run` prove common timing and return, `Stock` composes arbitrary finite lists, and `Dfa.raw` in the board file proves the cell equation for every prefix with blank exteriors. The replay tests all 1,024 instruction and input combinations using a final permutation to test each expected result.

The zero bit is physical. These probes still have a prescribed moving location and cadence. This result supplies bounded control with a compiled instruction stream. Generating the next instruction from a live source and establishing a fixed intrinsic halt alarm remain separate requirements.
