# Scheduled transfers with two unbounded inputs

`Rule30.Two.Feedback.Control.Boundary.correct` extends [the four-state compiler](../control/README.md) to all natural starting values of X and Y. It uses the same three physical commands and the same stationary 137-site detector. For a finite set of labels, each label supplies a successor, one of the 60 admissible four-state maps and a four-bit acceptance mask.

Each pass with X positive decrements X and advances the schedule. If Y exceeds three, the pass decrements Y once. Otherwise it applies the current map to Y. On X zero the program checks the acceptance bit at index min(Y,3). The source uses ordinary INCY, DECY and DECX instructions. In particular, the Y>3 case consists of four successful DECYs followed by three INCYs. `Boundary.advance` bounds each instruction by 1 to 6006 Rule 30 ticks. The schedule advances independently of the result. Neither counter has an unbounded growth operation in this family.

## Direct tests

Let h = max(Y−3,0). At launch the independent packet holds min(Y,3). Each pass consumes one h token when one is present. All four low Y values use **identical tape cells** to the left of the packet. The eight cases of the initial packet and an inverted flag are handled by the same transfer proofs.

| Time from pass start | Offset from current center | Meaning |
| --- | ---: | --- |
| 0 | −1598 | X = 0 |
| 0 | −1 | h = 0, equivalently Y ≤ 3 |
| 0 | 40, 77 | Two bits of min(Y,3), low bit first |
| 1 | 72 | Y = 0 |

The first two flags distinguish all four possibilities. For the far site, `Boundary.flags` proves that 27 packed three-letter beginnings determine the cell for every continuation. It replays 84 shielded 13-tick commands and uses the uniqueness of the inverse. The last flag is computed by Rule 30 inside the evolving packet.

`Boundary.any_test` gives all three tests and the outcome after one intervention on any pass, including exit. When Y ≤ 3, `Boundary.counterfactual` identifies the edited outcome with halting from the same remaining source label and X and with Y replaced by Y+2 modulo four. For Y>3 the intervention changes the underlying level to 1 while keeping all h tokens, so its exact result is stated at the physical representation level.

## Reproduce

```sh
lake build Rule30.TwoFeedbackBoundaryTrace
python3 -m unittest discover -s tests -p test_two_feedback_boundary.py
python3 -m research two_feedback_boundary 3 4 1230 --accept 2
python3 -m research two_feedback_boundary 3 4 1230 --accept 2 --edit 2
```

Starting with X=3, Y=4, the first command decrements Y to 3 and the next two transfers rotate it through 0 to 1. The detector fires at tick 24405. In the comparison run one cell at tick 4369 and site 9318 changes. It carries the zero test for Y=0. The subsequent packet has level 3 and no detector event occurs. The simulation never reloads a register or edits an instruction.
