# A stationary register for all eight triples

The program `0, 1, 01` from the [Twin NOR experiment](../../watch_head_canal/twin_nor_fifo/README.md)
runs from **any three-bit initial word**. The initial word is supplied
as one of eight packets. This result concerns the terminal computation.
There is no arbitrary-length feeder attached to it.

[Three direct landings](../../../Rule30/TagRelayApexTriple.lean) share seven
extra spins and the same 17,294-tick duration. The two leading 19-bit
keys, the number of legal labels and the head sampling time at site
−525 vary with the cursor alone.

| Cursor | Keys | Legal states | Head sample |
| --- | --- | --- | --- |
| 0 | 506434, 70467 | 14 | 797 |
| 1 | 16327, 523775 | 12 | 759 |
| 2 | 248198, 7169 | 10 | 702 |

Every step returns the register to the origin and consumes exactly one
instruction from the fixed western program. State 5 denotes empty at
all three cursors. [Triple.physical](../../../Rule30/TagRelayApexTripleRun.lean)
proves the complete cyclic tag correspondence and all-tick Beacon
alarm from one encoding with periodic exteriors. At site −884 the
Beacon pattern begins exactly 2,109 ticks into every empty visit.

| Input | First empty visit |
| --- | --- |
| 000 | 3 |
| 100 | 4 |
| 010 | 5 |
| 111 | 11 |
| 001, 011, 101, 110 | never |

The positive trajectory from 111 includes a two-bit write behind two
older bits, taking 101 to 0101. The [Python replay](tag_relay_apex_triple.py)
samples four occupancy flags, four data bits, the empty sample and the
38-bit message on every intermediate visit, then checks the final
register. The head and slot probes in this replay are numerical checks.
The formal result uses the returned register and the unclocked detector.

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_triple 111 --steps 12
python3 -m unittest discover -s tests -p test_tag_relay_apex_triple.py -v
lake build Rule30.TagRelayApexTripleRun
```
