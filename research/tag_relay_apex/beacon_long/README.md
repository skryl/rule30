# A rolling alarm for arbitrary maps on sixteen states

Every command may choose a different full table `f : Fin 16 → Fin 16`.
It may permute, merge or erase labels. On the stationary
[Bridge](../../../Rule30/TagRelayApexBridgeCompile.lean) implementation, one
**fixed test on site −884** detects every visit to phase five. The
observer does not know the tables, their length, the starting label
or the turn times. It tests every ordinary tick.

Starting from label i, let `i[0] = i` and `i[n+1] = f[n](i[n])`.
Matches start exactly at

```
541678 n + 2109       for i[n] = 5
```

[The infinite version](../../../Rule30/TagRelayApexBeaconLongTable.lean) applies
to any sequence of tables on one orbit. Its western program may be
nonperiodic. [The finite version](../../../Rule30/TagRelayApexBeaconLongStock.lean)
includes the initial state, every intermediate state and the final state,
then stays quiet forever. All finite programs use the same period-101
western background and a zero east.

## Recognizer

The [shorter Beacon tests](../beacon/README.md) use the same
principle. Here the full word has 146,969 ticks. It starts with
`0111001` and continues with `baseline(2109+j)` at offsets
`7 ≤ j < 146969`. There is an equivalent **379-sample** test.

1. Check the first seven samples.
2. For each `0 ≤ k < 372`, put `b = 395 k + 417`. In the predetermined
   reference word, choose the first high among offsets b through b+6.
   Check that single offset for a high in the observed window.

The 372 offsets are fixed once for all programs. The first ones are
417, 816, 1207 and 1603. [The mask proof](../../../Rule30/TagRelayApexBeaconLongWord.lean)
shows that a suitable high always exists.

The Apex flight has distance 43,639. Its clean prefix covers ticks 0
through 394,912. The seven-sample test is exact for windows starting
entirely in this prefix. Any other candidate must be within 146,771
ticks of the next launch. If d is that distance, take
`k = floor((d−1)/395)`. The chosen high lands at an offset between
22 and 422 in the next launch, where a common blank strip makes it
impossible. This excludes arbitrary intervening frames, even in the
long moving part of the command.

A last reader with `24 × 101` extra spins has room for the full word
and keeps the same background phase. Its uncontrolled suffix fits in
the same bound. The terminal release into stock supplies the same blank
strip, and the seven-sample signature is absent forever thereafter.

## Replay

The sample table maps i to `(i²+3i+1) mod 16`. With two copies, the
single-cone replay checks 1,311,364 consecutive samples. Each column below
contains 2,765 seven-tick candidates.

| Input | Observed register path | Only alarm start |
|---:|---|---:|
| 5 | 5, 9, 13 | 2109 |
| 1 | 1, 5, 9 | 543787 |
| 0 | 0, 1, 5 | 1085465 |

With one copy the input 0 goes to 1. None of its 1,627 candidates
passes the full or sparse test. The example is a noninjective map.
The same implementation accepts arbitrary tables as hexadecimal
images of phases 0 through 15, in that order.

```sh
make orbit_fast preload_fast
python3 -B -m research tag_relay_apex_beacon_long 0 15b3d9779d3b51ff 15b3d9779d3b51ff
python3 -B -m unittest discover -s tests -p test_tag_relay_apex_beacon_long.py
lake build Rule30.TagRelayApexBeaconLongStock
```

The replay computes only the [necessary western suffix](../../../Rule30/TagRelayApexSelvedgeWideCone.lean).
Its agreement with the full stock board covers every complete observed
window. Both numerical tests run on the raw column before comparison to
the label sequence. The proof extends to all future ticks.

The detector reports membership in a specified register state.
The sixteen-state register is finite. Applying this result to a tag
system requires a physical state transition that makes phase five
mean emptiness.
