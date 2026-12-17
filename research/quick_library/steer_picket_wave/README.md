# One command crosses thirteen stationary gaps

Two raw cells at sites 96 and 97 control a signal on a single Rule 30
orbit. Site 93 computes their NOR at tick 4. Three inputs produce a
low there, but **only input 10 reaches site 2**. Its receiver gives
the first `101` at site 0 on ticks 656 through 658. The other three
inputs leave site 0 repeating `1001` forever.

| Input at sites 96, 97 | Site 93 at tick 4 | First 101 at site 0 |
|---|---:|---:|
| 00 | 1 | Never |
| 01 | 0 | Never |
| 10 | 0 | Tick 656 |
| 11 | 0 | Never |

These are statements for every possible continuation from site 704.
The first pulse by itself does not determine the outcome. The other
nearby bits also evolve, so equal pulses need not travel equally far.

## Follow input 10

All stations stay in place and visit every four ordinary ticks.
The second row of each table gives the first visit reading a low.

| Site | 93 | 86 | 79 | 72 | 65 | 58 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Tick | 4 | 48 | 100 | 152 | 204 | 256 | 308 |

| Site | 44 | 37 | 30 | 23 | 16 | 9 | 2 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Tick | 360 | 412 | 464 | 516 | 568 | 612 | 656 |

To test the role of each station, take a separate copy of input 10.
Invert the passing low at any one of the thirteen sending sites
from 93 through 9 at the tick listed above. **Every one of the
thirteen changes suppresses the final alarm forever.** The site 0
trace remains exactly `1001` repeated, including windows crossing
the edit. The ordinary run contains no edit.

## Installation and replay

For all sites below 94 write zero at residue 1 modulo seven and one
elsewhere. Starting at site 94 write 610 bits of this integer, least
significant first, including the leading zeros of the packed value.

```python
key = 0x211f492b8df0 | (a << 2) | (b << 3)
```

Sites 94 and 95 are therefore zero. Sites 96 and 97 contain a and b.
The suffix starting at site 704 is completely free.

```sh
python -m research quick_library_steer_picket_wave 1 0
python -m research quick_library_steer_picket_wave 1 1 --suffix 010011
python -m research quick_library_steer_picket_wave 1 0 --cut 51
python -m unittest discover -s tests -p test_quick_library_steer_picket_wave.py
lake build Rule30.QuickLibrarySteerPicketWaveDistance
```

The replay reports the backend, the first observed low at each pin
and the first detected alarm. A diagnostic reports the bit at the
edit time before inverting it. The simulator runs a finite interval.
The Lean proof establishes silence for all later times.

## What this settles

[Board](../../../Rule30/QuickLibrarySteerPicketWaveBoard.lean) defines the seed.
[Trace](../../../Rule30/QuickLibrarySteerPicketWaveTrace.lean) checks a pin's
first low or proves an infinite sequence of highs by reaching a
zero-rank state from [Vault](../steer_picket_vault/README.md).
[Run](../../../Rule30/QuickLibrarySteerPicketWaveRun.lean) proves the four
outcomes. [Compare](../../../Rule30/QuickLibrarySteerPicketWaveCompare.lean)
proves the diagnostic interventions.

[Distance](../../../Rule30/QuickLibrarySteerPicketWaveDistance.lean) takes
a snapshot on tick 4 and shifts the receiver to prove all fourteen
finite tests at distances 0 through 13 in
[Rim](../steer_picket_rim/README.md). The same signal supplies
these examples. Arbitrarily long transmission and a trigger coupled
to an unknown-time tag computation remain open.
