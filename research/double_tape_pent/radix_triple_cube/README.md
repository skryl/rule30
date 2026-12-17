# Two simultaneous inputs on the quiet cyclic tag orbit

On the [101, empty, empty loop](../radix_triple/README.md),
take the raw row 60,242 ticks into any productive turn of the
nonhalting run from 1. Sites 4,289 and 4,294 are both high. Set those
two initial cells independently to H and J and leave every other cell
alone. The four resulting ordinary Rule 30 runs share periodic exteriors.
The 11 row is exactly the original orbit.

The machine writes **H XNOR J**, **NOT J**, then **H AND J**. The
first two outputs retain both inputs. XOR of the first two recovers H
and complementing the second recovers J. The last write controls the
actual next productive command after two intervening deletions.

| HJ | First three command bits | Writes | Tape at next productive turn | First alarm |
| --- | --- | --- | --- | ---: |
| 00 | 011 | 110 | Empty | 149,334 |
| 01 | 000 | 000 | Empty | 10,260 |
| 10 | 111 | 010 | Empty | 149,334 |
| 11 | 100 | 101 | 1 | Never |

These times count from the two-input row. Every alarm repeats at
intervals of 69,537 ticks. The fixed spatial word and the fixed
temporal word at site −850 have exactly the same start times.

## How the answer returns

The two raw sites belong to the first regenerated command and the
eastern packet at the same instant. The opcode high bit and the
packet's bit 4 jointly select one of four output labels after
six 13-tick commands. The other two command highs appear at ticks
1,027 and 2,054. Both are NOT J. All of the following cells are
in the same unmodified orbit.

| Tick | Site | Observation |
| ---: | ---: | --- |
| 4,106 | 2,402 | H XNOR J |
| 6,147 | 1,460 | NOT J |
| 8,188 | 518 | H AND J |
| 9,295 | 4, 6, 7 | All three writes at the station, first inverted |
| 71,591 | 3,341 | AND as third command |
| 75,684 | 1,460 | AND as second write |
| 140,101 | 3,815 | AND as second command |
| 143,180 | 2,402 | AND as first write |
| 148,369 | 4, 6, 7 | Ordinary CTS input 1 or empty, at phase zero |
| 208,611 | 4,289 | AND as productive command |
| 217,906 | 4, 6, 7 | Station holds 101 or empty |

The input pair is a gate setting. Its two bits do not in general
spell the initial CTS tape. At tick 148,369 the complete CTS input
is given by the gate output. From this point the verified simulation
of the ordinary cyclic tag program applies directly.

## A prepared three-site variant

A second shared encoding admits all eight settings of H,J,K at sites
4,289, 4,292, 4,293. The same western command sequence is used. The
eastern packet is prepared, with a five-bit word 19 + 4J + 8K starting
at site 4,290 in low-bit-first order and zeros to the right. The three
command highs are H, K, J XOR NOT K. These distinguish all eight inputs.

The writes are H XOR K, J XOR NOT K, and (H XOR K) AND (J XOR K).
Thus K selects between AND and NOR. The first two writes now preserve
two bits. The station is still three cells of logical storage, with
one dependent output. The return time and alarm test are unchanged.

## Verification

```sh
lake build Rule30.DoubleTapePentRadixTripleCubeThree
make orbit_fast preload_fast
python3 -m research double_tape_pent_radix_triple_cube 10 --scan
python3 -m research double_tape_pent_radix_triple_cube 000 --scan
RADIX_CUBE_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_triple_cube.py
```

The Python runs use exact finite cones through the next productive
return. They check the complete western command tapes, all writes,
four station returns and the sensor column. The Lean proofs hold
for all future time. The main entries in
`Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube` are
`And.experiment`, `And.recovered`, `Flow.restart`, `unique` and
`experiment`.
