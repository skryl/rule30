# Two Rule 110 updates and a stationary alarm

Treadle takes one fresh raw bit per block. Four startup blocks prime
a fixed register. Every later block adds one cell to the second
Rule 110 update. On a positive answer a 4,580-cell pattern appears
and one fixed site misses a high. On a zero answer both detectors
stay quiet. The [all-time theorem](../../../Rule30/ForwardLoomTreadleSignal.lean)
covers every ordinary tick of one uninterrupted Rule 30 orbit.

The repeating raw stream 0101… gives a useful intervention. Its first
Rule 110 layer consists of ones and its second layer of zeros. At a
return late in the computation, clear just the oldest stored answer at
site 7. The next triple becomes 011, the next answer becomes one, and
the sensor misses exactly one high in its entire future. The ensuing
register phase already agrees with the original at the next return.
This edit tests causality. The ordinary transducer makes no edits.

## What the machine retains

Write f for the elementary Rule 110 table. Just before raw bit e
enters, let a,b,c,d be the last four raw bits. The possible tuples

    (U, V, c, d) = (f(a,b,c), f(b,c,d), c, d)

number exactly nine. The table lists the encoding into the
[nine-phase stationary return](../../hidden_tile/holly_nine_return/README.md).

| Tuple | 0000 | 0011 | 0101 | 0110 | 1000 | 1011 | 1101 | 1110 | 1111 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Phase | 1 | 2 | 3 | 4 | 5 | 8 | 0 | 7 | 6 |

The fresh bit selects one of two fixed instruction strings. The
block writes W = f(c,d,e), uses H = f(U,V,W) to control the alarm,
and ends with (V,W,d,e) in the very same encoding. The first four
blocks use a quiet version of the observation instructions with
identical net effect. The initial phase for the raw stream is always
1, representing 0000.

| Instructions | Raw 0 | Raw 1 |
| --- | --- | --- |
| Write W | 326163464610 | 326466080200 |
| Compute H | 438 | 438 |
| Observe | 5555 | 5555 |
| Return | 2464410000 | 4260286820 |

Use 0000 for the quiet observation. Each instruction takes 12,287
ticks. [The transition proofs](../../../Rule30/ForwardLoomTreadleTables.lean)
check both inputs and all sixteen histories. The only input-dependent
choice of block is the fresh raw bit. A western half-line supplies
these commands. Every eventually periodic raw stream has an encoding
by a finite patch on periodic exteriors, by
[Treadle.periodic](../../../Rule30/ForwardLoomTreadleLine.lean).

Number the raw bits starting at n = 0. Relative to tick T = 356323 n,
the following [readouts](../../../Rule30/ForwardLoomTreadleRead.lean) are fixed.

| Relative tick | Site 7 | Complement of site 4 | Complement of site 6 |
| ---: | --- | --- | --- |
| 0 | U | V | d |
| 147444 | W | | |
| 184305 | | H | W |
| 356323 | V | W | e |

For a Rule 110 row v and starting site j, take raw bit n from
v(j+n−2). [Line.row](../../../Rule30/ForwardLoomTreadleLine.lean) identifies H
at block k+4 with the exact second update of v at site j+k, for every
k ≥ 0 on this orbit. U,V,W are the three neighboring first updates.

## Physical detection

Instruction 5 sends phase 4 to 6, 6 to 0, 0 to 3 and 3 to 4. Only
the visit starting at phase 4 causes a mark. Four consecutive uses
of instruction 5 restore every phase. If H = 1 the phase just after
the compute step is one of 4,3,0,6. Its position p in this list,
starting at zero, selects the unique marked visit. The register
selects this visit physically. No slot is selected by the installer.

For every marked block both detectors start at

    T + 185257 + 12287 p

The spatial detector occupies sites −4964 through −385. The vertical
detector reads 4,096 ticks at site −869 and has a missing high 486
ticks after the start. The two exact pattern tests are those of the
[Nine detector](../../../Rule30/HiddenTileHollyNineDetector.lean). Neither needs
a clock input or a decoded register. There are no extra starts during
startup, unmarked blocks, or between the candidate dates.

## A one-cell test after arbitrarily many returns

Start with the ordinary cold encoding of 0101… . After the four quiet
blocks, site −869 has period 712646. For any r ≥ 0 set

    D = 1425292 + 712646 r

At D the ten low sites of the returned packet are 643, low site first.
Clearing x(7) makes 515, another valid packet. The
[extra two sites](../../../Rule30/ForwardLoomTreadlePin.lean) needed beyond the
usual phase-zero representation follow from the last ordinary command
of the previous block. [Cold.contact](../../../Rule30/ForwardLoomTreadleReturn.lean)
proves this at every indicated return.

| Observation | Original | After clearing site 7 |
| --- | --- | --- |
| U,V,W at their contacts | 111 | 011 |
| H at D+184305 | 0 | 1 |
| Spatial and vertical starts | None | Only D+197544 |
| Site −869 at D+198030 | 1 | 0 |
| Site −869 at every other tick | Same | Same |

[Cold.loss, Cold.spatial and Cold.vertical](../../../Rule30/ForwardLoomTreadlePulse.lean)
include the entire trajectory before the intervention, including
windows straddling it. The edit changes no other site at D. The proof
of resynchronization concerns the register phase and the sensor trace.
It makes no claim of equality of the whole rows after the edit.

## Replay and scope

```sh
python -m research forward_loom_treadle 0010101101
python -m research forward_loom_treadle 0 --warm --raw
python -m research forward_loom_treadle 0 --warm --lower --raw
python -m unittest discover -s tests -p test_forward_loom_treadle.py
```

Without `--raw` the program reports the phase reference. With
`--raw` it prepares a finite prefix and samples the actual Rule 30
light cone at all visits and all sensor ticks. It checks the whole
spatial word at each instruction anchor. The all-tick spatial exclusion
comes from Lean. The warm option starts at the ten-cell contact reached
after 0101, saving four blocks of raw evolution. Native replay is
recommended for a full scan.

The timed layer readouts are external observations. The alarm is a
literal pair of physical patterns for a second-layer one. The machine
retains overlapping first-layer values for two updates. Its western
program still supplies the raw stream, and it does not route the whole
second layer back as the next raw stream. This gives neither unbounded
Rule 110 iteration nor a general cyclic-tag halt detector.
