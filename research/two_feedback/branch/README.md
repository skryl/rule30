# A live program bit and two counters

`Rule30.Two.Feedback.Control.Branch.correct` gives a family of ordinary two-counter programs with two physical choices of label on each pass. Both starting counters are unrestricted. The external schedule selects the transfer table. The current program bit and Y select the next bit on the running board.

The input stores h = max(Y−1,0) unary symbols and a four-state packet. The index of this packet is `2*pc + (Y != 0)`. All four combinations of the PC bit and Y in {0,1} use exactly the same command tape. Changing the starting label leaves this tape unchanged for every X and Y.

Each pass with X positive consumes one unit of X. For Y greater than one it decrements Y and preserves the branch bit. For Y equal to zero or one the scheduled [four-state transfer](../control/README.md) computes the outgoing bit and Y together. A prescribed output Y permits **every Boolean function** of the old PC bit and the zero test as the next PC bit. When X reaches zero, a four-bit mask selects which final combinations halt.

## Physical choices

The compiler reuses the two natural inputs and the flag locations of [the boundary loop](../boundary/README.md), with a different packet interpretation.

| Relative tick | Relative site | Signal |
| --- | ---: | --- |
| 0 | −1598 | X = 0 |
| 0 | −1 | Y ≤ 1 |
| 0 | 77 | Current PC bit |
| 1 | 56 | Y = 0 |
| 2 | 70 | Y = 0 |

The two zero signals agree on every legal pass. Inverting site 56 on tick one forces the PC bit seen by the actuator to one. Inverting site 70 on tick two forces it to zero. Both preserve the incoming Y and the tape. The source DECY is timed at the first copy when the bit is zero and the second when it is one.

The ordinary run is autonomous. Interventions are counterfactual experiments. `Branch.any_test` relates the result of one edit on any lap to halting at the chosen source label with the remaining counters unchanged. `Branch.arbitrary` gives exact stationary detector timing for any series of such edits, at most one per lap. The replay `Branch.movie` uses only the board, slot counts and requested edits. `Branch.original` proves the empty experiment is the original Rule 30 run.

The alphabet still imposes a restriction. `Branch.same_y` proves that outgoing Y is independent of the live PC bit. The schedule index advances unconditionally, and X only counts down. This leaves open the problem of implementing general two-counter control.

## Reproduce

```sh
lake build Rule30.TwoFeedbackBranchTrace
python3 -m unittest discover -s tests -p test_two_feedback_branch.py
python3 -m research two_feedback_branch 3 2 0 3012
python3 -m research two_feedback_branch 3 2 0 3012 --force 2 1
```

The schedule in the example has one label and toggles the live bit whenever Y is zero. The ordinary run reaches Y=0 on lap two. The next bit is one and the only detector hit is at tick 29501. The second command inverts the zero cell at site 11150 on tick 5461. The next bit becomes zero and the detector stays silent. Multiple `--force LAP PC` options can be combined.
