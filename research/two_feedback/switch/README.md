# Two-way PC and Y control

In this encoding a physical Rule 30 slot exchanges two live signals. Site 77 holds the program bit. Site 80 is true exactly when Y is zero. On an ordinary exchange slot, the next program bit equals the current Y-positive bit, and the next Y-zero bit equals the current program bit. Both can affect the same subsequent detector event.

The encoding uses packet index `2*pc + ((Y != 0) XOR pc)`. For Y at most one the four inputs all use the same left tape. The excess max(Y−1,0) is unary. A high pass drops one excess symbol and preserves the program bit. A low pass executes the scheduled [four-state transfer](../control/README.md). Both initial counters may be arbitrarily large.

| Incoming packet | PC | Y in the low region | PC after rotation | Y after rotation |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 1 |
| 1 | 0 | 1 | 1 | 1 |
| 2 | 1 | 1 | 1 | 0 |
| 3 | 1 | 0 | 0 | 0 |

This is a different interpretation of the same four-state alphabet used for [independent PC writes](../branch/README.md). Its invariant is explicit. `Switch.parity_limit` proves that the outgoing XOR of PC and low Y depends only on their incoming XOR. At a prescribed output XOR, `Switch.choices` realizes any Boolean function of the incoming bits as the next PC. Y is then determined by that XOR and PC. The schedule still advances independently, X counts down, and no unbounded growth rule has been added.

## Proof and direct replay

Build `Rule30.TwoFeedbackSwitchTrace`. The namespace is `Rule30.Two.Feedback.Control.Switch`.

* `correct` relates the ordinary two-counter program to a single fixed stationary detector. Each source instruction takes 1 to 6006 ticks.
* `exchange` proves the signal exchange 546 ticks later at the reference point moved 252 sites left. Every active and terminal pass starts with this slot.
* `any_test` gives the literal X-zero test at offset −1598, PC at 77, Y-zero at 80, PC complement at tick 11 and offset 69, and Y-zero at tick 37 and offset 57. The source DECY is timed at that final sample.
* Inverting either later sample alone reverses both returned signals. On a low pass the remaining outcome equals halting from the same X and the complemented PC and Y. On a high pass the high transfer repairs the perturbation before the following pass. The comparison changes one cell on one tick.

```sh
lake build Rule30.TwoFeedbackSwitchTrace
python3 -m unittest discover -s tests -p test_two_feedback_switch.py
python3 -m research two_feedback_switch 3 2 0 1230
python3 -m research two_feedback_switch 3 2 0 1230 --edit 1 --tap y
python3 -m research two_feedback_switch 3 2 0 1230 --edit 1 --tap pc
```

With the rotation table and acceptance by PC, the unedited run gives a unique hit at tick 29501. On lap one the Y test is at site 12159 on tick 3313 and the PC complement at site 12171 on tick 3287. Changing either eliminates the hit. All sample and detector values in the replay are read from a continuously evolved Rule 30 cone.
