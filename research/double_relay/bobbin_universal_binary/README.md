# An exact binary replay of the fixed interpreter

[UniversalBinaryExact](../../../Rule30/DoubleRelayBobbinUniversalBinaryExact.lean)
specializes the [binary compiler](../../../Rule30/DoubleRelayBobbinTrackTwo.lean)
to the [719-instruction interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean).
The eight appendants have lengths
`12, 12, 8, 8, 12, 28147498476371972, 0, 0`.
Neither the source program nor either source counter changes this table.
The first counter at entry 3 carries the whole instance.

## Exact sizes

The controller has 719 × 312 = 224328 letters. The marker alphabet adds
two companion symbols per letter and three fixed symbols. The selector
uses `B = 2097152`. A two-output entry consists of a shadow and two
check frames. The new check cell has no pointer or first marker. Hence
only the old cell may have a broadcast flag. With one payload bit per
frame the longest request has length

    (16 B + 1) + (18 B + 1) + (16 B + 1) = 50 B + 3.

A first cell holding both pointers attains this maximum for every
nonhalting instruction. Single-output requests cost at most `36 B + 2`.
The [general size proof](../../../Rule30/DoubleRelayBobbinTrackBinaryExact.lean)
also proves that latter bound sharp for a nonempty table of halts.

The common substitution word has `N = 16 B (50 B + 3) = 3518437309546496`
bits. For an entry value `n`, let `W = 2^(floor(log2 n)+1)` with
`log2 0 = 0`. The ordinary cyclic-tag input has exactly

    8 ((W + 1) N + 16 B W + 18 B)

bits. Each of the W initial cells is in the ordinary local start phase.
The final marker contributes the extra copy of N with framing of 18 B.

## Running the first decrement

```sh
lake build Rule30.DoubleRelayBobbinUniversalBinaryExact
python3 -m research double_relay_bobbin_universal_binary
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_universal*.py'
```

The one-instruction halt input starts at `(pc, X, Y) = (3, 823543, 0)`.
There are 1048576 initial cells, or 29514819791333967790080 bits in the
actual cyclic-tag input. The Python replay stores runs of identical
frames in a shared doubling tree. It performs 65 binary selections
(1572 sweeps). Every selection uses the current binary word and the
fixed substitution via [Track's symbolic replay](../../double_relay_bobbin_track/symbolic/double_relay_bobbin_track_symbolic.py).
The separate reader checks the markers, shadows and guards, and finds
`(4, 823542, 0)` among 2097152 cells. It supplies no input to later
selections. Lean proves the length and cell-controller result in
`exampleWidth` and `exampleFirst`. The sweep count comes from the replay.

This executes the first ordinary decrement. The whole halt takes
29768009946 ordinary instructions, proved separately in
[UniversalLiteral](../../../Rule30/DoubleRelayBobbinUniversalLiteral.lean).
The replay does not unroll that entire cyclic-tag trace or simulate a
physical Rule 30 detector. The moving observer remains a separate theorem.
