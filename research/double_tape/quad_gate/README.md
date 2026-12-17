# A recurring stationary alarm during two-bank arithmetic

A single fixed word at sites −23312 through −1 detects the live four-state
label before **every byte** of a two-bank transfer. A match leaves the
transfer running. The same detector reads the final result as the next byte
launches. Its guard occupies 29970 ticks and each arithmetic byte takes
9170 ticks. The proofs cover every intervening tick and the infinite future.

`Rule30.DoubleTapeQuadGateEdit` imports the Lean proofs under
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate`. The construction
combines the [four-state collision test](../quad_watch/README.md)
with the three-debit transfer in `DoubleTapeQuadTransfer`.

## Arithmetic and causality

For a job `u`, let `n` count the bytes of X and Y together. Choose an
enabled flag and a target in 0 through 3 for each boundary 0 through n.
The choices concern what to test. The register contents and the successful
test times are absent from the loader.

* `physical` proves `Job.Trace`. With initial state 3 the station requests
  `min(X,3)` debits from Y after attempting three debits from X. The
  final label equals 3 minus the unmet part of that request. All the
  actual byte writes remain available at their prescribed sites.
* `recurrent` characterizes the entire alarm stream. The only possible
  hit for index i occurs at tick `39140*i + 3330`. It occurs exactly
  when the test is enabled and the live label equals the target.
  `initial` and `relay` give those labels from the little-endian byte
  prefixes. An additional arbitrary high byte after Y provides a final
  ordinary boundary. The executable uses zero for that byte.
* `pulses` specializes to X = 2, Y = 1 and target 2 at every boundary.
  Both inputs admit any number of leading zero bytes. There are exactly
  n hits, at indices 1 through n.
* `single` and `edited` establish an intervention test. Toggle one
  physical write in X byte j, counting from zero. Any of its eight digits
  and any of the three writes works, including in a high zero byte. Now
  exactly the hits at indices 1 through j survive. The edited computation
  continues through the unchanged Y program. The loss of all later hits
  follows from its changed borrow state, including a proof that there is
  no accidental detection at the instant of the toggle.

The ordinary computation uses only Rule 30 after installation. A toggle is
a separate causality experiment. The byte banks and probes are finite
program data. The construction does not feed an arbitrary result word
back into another unbounded computation.

## Why the detector is sound

For parameter k, a probe uses an entrance permutation, an identity or
reversal table, 2k copies of the transposition swapping 1 and 2, and an
inverse restoring the register. The first permutation maps the tested
label to zero. The detector requires state zero and the complete lower
strip for identity followed by the 2k transpositions. It therefore reads
`3330*(2*k+1)+2` consecutive sites.

Each possible occurrence supplies an actual table entrance followed by
the required transpositions. Two distinct nearby table entrances are
excluded by the stock collision argument. No transposition can equal
identity or reversal. Hence two guard starts, including hypothetical
ones, exclude spurious hits between them whenever their separation is
at most `13320*k+1`. The byte case uses k = 3 and separation 39140.
A disabled final guard leads into period-101 stock. Once the station has
left, a hypothetical hit would force another opening inside that stock.

`watch` gives an effective encoding on common period-101 and blank
exteriors for arbitrary finite streams of four-state loops with
`k ≥ 2` and payload durations at most `6660*k − 9989`. The patch
length bounds in `linear` grow linearly in the elapsed time through
the closing step. Each allowed loop may have a different duration.

## Replay

Build `orbit_fast` and `preload_fast` for the physical tests.

```sh
lake build Rule30.DoubleTapeQuadGateEdit
python -m unittest discover -s tests -p test_double_tape_quad_gate.py
python -m research double_tape_quad_gate --full
python -m research double_tape_quad_gate --size-x 2
python -m research double_tape_quad_gate --size-x 2 --edit 13 3
```

The full one-byte-per-bank run reports ticks 42470 and 81610.
With two X bytes the ordinary run adds 120750. Editing write 3 of
digit 13 flips site −365 at tick 69907 and leaves only 42470.
The command-line default uses an exact finite cone through all queries.
`--full` builds the common exterior and also replays beyond the close.
Both versions compare the entire stationary word at every sampled tick.
