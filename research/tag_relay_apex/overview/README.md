# Sixteen phases return to the same sites

All 16 [Holly Sixteen phases](../../hidden_tile/holly_sixteen/README.md) now have distinct eastbound delays, one synchronized receiver and a common landing back on their original alphabet. Each return starts the next one with the same input contract. Every cell immediately east of the phase word is free. The control west of site 0 is independent of the phase.

The baseline turn takes **16,692 ticks**. An extra `k ≥ 0` spins costs `86k` ticks. The result is the listed successor plus `k` modulo 16. A sequence of spin counts can be chosen in advance and compiled without knowing an input or computing any intermediate label. On one unedited Rule 30 orbit the sequence `0, 2, 5, 1` takes input 0 through phases **2, 12, 9, 13** at successive returns.

| Phase | Delay | Received 38-bit word | Next phase at k = 0 |
| ---: | ---: | ---: | ---: |
| 0 | 18 | 16008408160 | 2 |
| 1 | 24 | 96062050871 | 1 |
| 2 | 14 | 97698805507 | 10 |
| 3 | 27 | 119202814176 | 6 |
| 4 | 10 | 206905737662 | 13 |
| 5 | 0 | 108713688955 | 11 |
| 6 | 2 | 106371359806 | 8 |
| 7 | 20 | 246228461040 | 3 |
| 8 | 16 | 7701531843 | 7 |
| 9 | 3 | 73249958115 | 12 |
| 10 | 12 | 268378935640 | 9 |
| 11 | 21 | 212059573710 | 5 |
| 12 | 11 | 115210604659 | 4 |
| 13 | 13 | 110310769823 | 14 |
| 14 | 25 | 216011857432 | 15 |
| 15 | 22 | 248656347136 | 0 |

## Launch and lane

All packed words have bit zero at the westernmost site. Start the phase word at site 0 with the width from [Sixteen](../../hidden_tile/holly_sixteen/hidden_tile_holly_sixteen.py). Use the 27-bit key `0x4da5266` and run 22 ticks, then a 1,280-cell blank climb for 640 ticks. At tick 662 the 400-site pulse starts at site −645. Relative to that site, put `0xd60ac6a9250a5eb4` in sites −64 through −1 and stock bit `(75+j) mod 101` at every earlier site j of the lane. [The compiler](../launch/tag_relay_apex_launch.py) installs those cells via the inverse western control before tick zero.

For any distance parameter `n ≥ 148` and candidate delay `r ≥ 0`, sample the following tick and site.

```
t = 2162 + 10n + 9r
j = n − 881 + 11r
```

Each earlier candidate is high. The first low occurs at the listed delay. [ApexLane](../../../Rule30/TagRelayApexLane.lean) proves this for the whole input family and supplies the two boundary cells up to delivery and the full prefix of `2r+2` at delivery. The lane needs the prescribed western sites only down to `−1738−9n` in the pulse coordinates. [ApexStockCode](../../../Rule30/TagRelayApexStockCode.lean) also gives one finite launch for every distance at once, using 3,967 shared western cells and a period-101 western tail. This latter input measures the delays without installing the returning receiver.

## Return geometry

Set `n = 1291 + 7k`. The following coordinates are relative to the original phase word.

| Event | Tick | Left site | Width |
| --- | ---: | ---: | ---: |
| Pulse | 662 | −645 | 400 |
| Receiver face | 2162 + 10n | n − 2542 | 1661 |
| Message | 3522 + 10n | n − 1182 | 38 |
| Landed phase | 3782 + 10n | n − 1291 | 27 to 38 |
| After k spins | 16692 + 86k | 0 | 27 to 38 |

The [receiver constants](tag_relay_apex_message.py) and [Lean checks](../../../Rule30/TagRelayApexChart.lean) give identical two-cell boundary histories throughout 1,360 ticks. The first eight sites of the resulting word distinguish all labels. The common landing uses three 19-bit keys `506793, 70467, 234614` for 13 ticks each, followed by 13-bit `5467` for 13 ticks, then thirteen copies of 23-bit `612993` for 16 ticks each. This gives 260 ticks with displacement −109. Each optional extra spin moves seven sites west, absorbing seven more units of distance.

[ApexReturn](../../../Rule30/TagRelayApexReturn.lean) proves the return and release of the requested continuation. [ApexCommand](../../../Rule30/TagRelayApexCommand.lean) proves finite composition with exact additive cost. The [crossing into Holly Four](../../../Rule30/TagRelayApexCross.lean) uses a different 1,518-site receiver over 1,249 ticks, then a 170-tick landing. With `n = 1229` that conversion returns to site 0 at tick 15,871.

The 16 labels retain four bits. This is finite storage. An unbounded FIFO and the automatic production of future controls from released data are still separate problems for a cyclic tag machine.

## Reproduce

```sh
make orbit_fast preload_fast
python -m research tag_relay_apex_lane --distance 1838
python -m research tag_relay_apex_message
python -m research tag_relay_apex_return 0 1
python -m research tag_relay_apex_cross --spins 2
python -m unittest discover -s tests -p 'test_tag_relay_apex_*.py'
lake build Rule30.TagRelayApexStockCode Rule30.TagRelayApexCross Rule30.TagRelayApexCommand
```

The accelerated tests inspect the entire 38-bit handoff, every returned phase word and the released continuation. The launch search used short common western histories and many candidate stock patches. Its candidate rankings were heuristic. The accepted paths are checked directly on the exact words, including the unknown eastern material, by [ApexTable](../../../Rule30/TagRelayApexTable.lean) and [ApexChart](../../../Rule30/TagRelayApexChart.lean).
