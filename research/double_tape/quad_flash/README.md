# Stationary readings inside unmodified four-state arithmetic

Choose any one of the four labels. Every 80-turn loop produces a match
at tick 1612 after launch exactly when the selected label is its return
value. The period remains 9170 ticks. There are no other matches, including
between launches and after a finite run closes. The detector reads a
single contiguous word starting at site −5335. Its length for labels
0 through 3 is 4630, 4631, 4626 and 4630 respectively.

This complements [programmable boundary probes](../quad_gate/README.md).
Here the arithmetic itself produces all four recognizable words, and the
receiver can choose its target without any change to the initial tape.

## Statements

Build `Rule30.DoubleTapeQuadFlashEdit`. The following results live in
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash`.

* `live` covers infinite streams of arbitrary 80-turn devices. `specified`
  and `linear` give finite encodings with common period-101 and blank
  exteriors, with patch lengths linear in the runtime.
* `physical` and `observed` apply to the entire two-bank transfer. Each
  output label reports at `9170*i+1612`, counting from byte zero.
  `request` tests the last X byte for any chosen value of `min(X,3)`.
  `answer` reads the Y deficit label. `enough` detects label 3 on the
  final byte exactly when `min(X,3) ≤ Y`.
* `pulses` and `altered` use X = 2, Y = 1 with arbitrary zero padding.
  Label 2 occurs in every byte. Flipping any of the three writes at
  any X digit removes the label 2 event **in that byte and all later
  bytes**, with no extra detections. `single` specifies the one changed
  site. This diagnostic intervention is separate from the ordinary run.

## Why there are no extra matches

Each collision has a long western interval of period-101 stock. The
detector consists of 4589 stock cells followed by the label's complete
expanded signal. The first 19 signal bits already distinguish the four
labels. A candidate occurrence determines a genuine westward continuation
of the stock and launches a right-going marker.

`Seen.gap` excludes every distinct such occurrence within 4585 ticks,
half the byte period. For nearby times the two stock phases and markers
would contradict the collision lemma. For larger offsets in this range,
the entire eight-bit signal prefix would lie in plain stock. That word
does not occur at any phase. To exclude late hits after closing, project
a hypothetical marker forward by 375 or 460 ten-tick strides. Its
nine-bit head would then have to occur inside the closing stock or the
permanently undisturbed exterior. Neither permits that word.

The infinite-stream theorem does not supply finite data for an arbitrary
infinite program. The finite encoding still consumes the two byte banks
once. Feeding newly computed operands back for unrestricted reuse remains
a separate requirement.

## Reproduction

Build `orbit_fast` and `preload_fast` for the physical tests. The executable
builds the full patch, reads every intermediate subtraction and compares
all four complete detectors on every tick through 404 ticks after closure.

```sh
lake build Rule30.DoubleTapeQuadFlashEdit
python -m unittest discover -s tests -p test_double_tape_quad_flash.py
python -m research double_tape_quad_flash --size-x 2
python -m research double_tape_quad_flash --size-x 2 --edit 13 3
```

The ordinary example gives label 2 at ticks 1612, 10782 and 19952.
The edit in the high X byte leaves only the first label 2 hit.
