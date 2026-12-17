# An output bit feeds the phase register

The comparison site used in [Print](../print/README.md) and
[Rail](../rail/README.md) lies on the computation path. At any command,
change just its output at tick 8. After another 31 ticks a different
**valid** phase packet appears. The remaining command stream is
intact. Every later register is different and so is the next enabled
five-bit output, however far down the stream it occurs.

| Incoming phase | Low instruction | Low with flip | High instruction | High with flip |
|---:|---:|---:|---:|---:|
| 0 | 3 | 2 | 0 | 3 |
| 1 | 4 | 3 | 1 | 3 |
| 2 | 0 | 3 | 4 | 3 |
| 3 | 1 | 2 | 3 | 2 |
| 4 | 2 | 1 | 2 | 3 |

The flip is a diagnostic intervention on a separate run. The
ordinary run uses only Rule 30. Persistence applies to the two
permutation commands of the five-state machine. More general
instructions can erase a distinction.

## Proof

Place the current packet at 0 through 7. The ordinary output is at
−1 after eight ticks. It is high precisely on the low instruction in
phase 4. The western edge of a change there can only reach −6 by
tick 13. [Wire](../../../Rule30/PentaDriveWire.lean) proves this leaves the
unread control field unchanged. [Feedback](../../../Rule30/PentaDriveFeedback.lean)
checks the packet through tick 39 with or without the flip, for
arbitrary eastern data. The certificate breaks the time interval into
one- and three-step checks with local bounds on the unknown eastern
edge.

[Lasting](../../../Rule30/PentaDriveLasting.lean) uses injectivity of both
permutations to extend the comparison across an arbitrary common
suffix. [Glyph](../../../Rule30/PentaDriveGlyph.lean) proves any subsequent
enabled glyph distinguishes the two packets.

This establishes a causal path through the register, which contains
only five states. It leaves the protected future command tape
unchanged. Delivering an unbounded queue of new commands still needs
a separate mechanism.

```sh
make preload_fast orbit_fast
lake build Rule30.PentaDriveGlyph
python -m research penta_drive
python -m unittest discover -s tests -p test_penta_drive.py -v
```
