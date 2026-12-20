# Preserving the counter through a physical branch

The physical `Flow.Aligned.zero` instruction takes an incoming live control of 0 and one of the five counts 0, 1, 2, 3 or 4. It leaves the count unchanged and replaces the control by the zero predicate. Its output drives any legal [Flow instruction](TWENTY_THREE_LOGIC_FLOW.md) on the same Rule 30 orbit.

The alternative `Flow.Bounded.zero` starts at either control value. It advances 894 rays and 608 ticks. The aligned version advances 676 rays and 456 ticks and supports the literal placement described below.

## Run a decrement with reload

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_aligned
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_logic_flow_aligned.py'
lake build Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedDemo
```

The caller picks count `i` and bit `b` at initialization. A single physical gate writes whether `i` is zero into the control. The following instruction has charge table `0012` and next-control table `1100`. This subtracts one on both positive-count paths. On either zero-count path it reloads the counter with the input bit. The counter has never been read back into the simulator.

| Incoming count | Generated control | New count if b = 0 | New count if b = 1 |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 1 |
| 1 | 0 | 0 | 0 |
| 2 | 0 | 1 | 1 |
| 3 | 0 | 2 | 2 |
| 4 | 0 | 3 | 3 |

The exact time-zero patch is supported on `[−6010−56i,0]`, with zero exteriors. For any fixed count, the bit `b` changes only site `−1677−56i`. At tick **4105**, site `−1905−56i` is high exactly when the updated count is zero. These facts are the Lean theorems `Aligned.clipped`, `Aligned.literal` and `Aligned.physical`.

The replay also displays the counts and controls at the two machine cuts. These are diagnostic measurements. At offset 8 of each twelve-tick group the observed trit is 1 for a Q pulse, 2 for marker M₀ and 0 for marker M₁. The diagnostic reader inspects up to five pairs of cells per cut. It does no work on the orbit and never determines which operation is applied.

## Why the literal is still a literal

The entrance changes the incoming marker to a longer fixed marker in 96 rays and five pulse periods. Next comes a 46-ray record with raw value `0x78b9b77ab25` in increasing ray order from the low bit. The five input cases share a 48-tick preamble. Twenty identical A tiles normalize their different continuations. A 254-ray projector writes the zero bit to the working control.

All times together give 38 periods of the twelve-tick pulse. Even this exact timing would leave a wiring question, because the 46-ray active region uses a different internal history. `Aligned.restored` checks that the history transported backwards through the two parts after the entrance exits as exactly nine Q periods. Adding the projector's reserved 29 periods gives `Aligned.stock`. The entire command can therefore precede a passive input word without coupling its literal to the rest of the row.

## Limits

`Aligned.dispatch` quantifies over every later legal one-step update and arbitrary continuation. It retains the original count on the way into that update. The proved input range is bounded. The general `Flow.sample` theorem reports zero for unbounded counts, without wiring that report into control. Extending a count-preserving branch to a growing range and keeping all later input sites local after many preceding operations remain open.
