# A two-register program supplies a cyclic tag tape

The [Twin NOR panel](../twin_nor/README.md) can do more than
send a packet. On the very same rows it displays every intermediate
tape of a cyclic tag system. When that tape first becomes empty,
a vertical `1001` ends at a cell three steps west of the panel origin.
A second `1001` reaches **absolute site −3**, which a detector can
watch from tick zero without knowing any coordinates or times.

This is a restricted computation. The fixed tag program is
`(0, 1, 01)` and the final pair `A,B` supplies the starting tape
`(NOT A)(NOT B)1`. Only four tapes can begin this stage. One first
empties at command 11 and the other three continue forever.
The preceding register program can have arbitrary length but has a
predetermined endpoint. No result here establishes an unknown-time
halt for arbitrary cyclic tag inputs.

## Try the generated inputs

```sh
make orbit_fast preload_fast
python -m research watch_head_canal_twin_nor_tag 00 2130 2130 2130
python -m research watch_head_canal_twin_nor_tag 00 2130 2130 2130 --flip 2 a
python -m research watch_head_canal_twin_nor_tag 00 2130 2130 2130 --flip 2 b
```

The first run updates the pair through 00, 10, 11, 00.
Two generated ones at tick 314 are consumed by the last instruction.
They produce the live zeros at tick 471. A change to either one at
tick 314 prevents both alarms forever. The edited runs serve as
causal tests. No edits occur in the first run.

| Command | Tick | Tape, head first |
| ---: | ---: | :--- |
| 0 | 471 | 111 |
| 1 | 472 | 110 |
| 2 | 478 | 101 |
| 3 | 479 | 0101 |
| 4 | 481 | 101 |
| 5 | 487 | 011 |
| 6 | 490 | 11 |
| 7 | 492 | 10 |
| 8 | 544 | 01 |
| 9 | 549 | 1 |
| 10 | 556 | 0 |
| 11 | 557 | empty |

The local alarm is at site 19841, tick 557. The independent detector
at −3 first reads `1001` at tick 62993. With `k` register instructions
and `n` extra groups of westward relays the panel starts at
`T = 157k`, relative to `D = 41(T+13(n+1))`. Local emptiness occurs
at `T+86` on the halting branch. The absolute alarm occurs at
`130T+1763+1677n`.

## What the reader does

A cyclic tag command removes one bit from the head. On a one, it
appends the current program word. Either head advances the program
counter modulo three. The replay runs this source machine to check
the observed tapes separately.

The **tape display** extracts occupied slots from a single row at
each prescribed command time. At the first command the slots are
inverted cells +33 and +29, then cell +2, all relative to D.
The eight initial layouts are fixed in `display` and `Tag.boot`.
After them the same three layouts repeat every 13 ticks.

| Command | Tick after T | Local tape display |
| --- | --- | --- |
| 8+3i | 73+13i | empty if −3 is high, else 01 if +2 is high, else 1 |
| 9+3i | 78+13i | 1 if +1 is high, else 01 |
| 10+3i | 85+13i | the bit at −2 |

The **alarm detector** uses none of these layouts or command times.
It recognizes just the four consecutive samples at absolute site
−3. The tag endpoint is a verified interpretation of a bounded
control and data mechanism. The proofs neither require nor establish
that every tape slot can be independently changed at every command.

## Verification

```sh
lake build Rule30.WatchHeadCanalTwinNorTagResult
python -m unittest discover -s tests -p test_watch_head_canal_twin_nor_tag.py
```

* [Frame](../../../Rule30/WatchHeadCanalTwinNorTag.lean) and
  [Read](../../../Rule30/WatchHeadCanalTwinNorTagRead.lean) prove the eight
  displays for every possible eastern suffix of the station.
* [Signal](../../../Rule30/WatchHeadCanalTwinNorTagSignal.lean) proves that
  the first high at +2 on the relevant samples occurs at tick 73
  on the positive branch. A closed eleven-cell set excludes all
  such highs forever on the other branches.
* [Tape](../../../Rule30/WatchHeadCanalTwinNorTagTape.lean) proves agreement
  through first emptiness or for every command forever, plus exact
  coincidence with the first local alarm.
* [Result](../../../Rule30/WatchHeadCanalTwinNorTagResult.lean) composes this
  with an arbitrary finite register program, the absolute detector,
  and replacement of either or both live bits at any one station.
  The exported theorems are `TwinNor.Tag.result` and `restart`.
* [Replay](watch_head_canal_twin_nor_tag.py) samples the raw rows,
  checks all displayed tapes and compares the two alarm traces.
  The simulation checks a finite horizon. Infinite silence is a
  consequence of the Lean proof.
