# All 256 transfers of the two live bits

The same four 102-cell packets as [the branch machine](../branch/README.md)
support **every** map from the pair (Y, PC) to the next pair when Y is 0 or 1.
Each map takes exactly 6,552 Rule 30 ticks. The packet returns 3,024 cells
to the left with the original interpretation of its bits. The rest of the
command tape is ready to run. No change of labels, inspection of the result
or intervention is needed between maps.

## The new permutation

Packet indices are `Y + 2*PC` at the bottom. In the transfer strings below,
digit i is the output index for input i. Concatenate letters in time order.
A turn takes 13 ticks and moves the packet reference position six cells left.

| Letter | Transfer | Turns | Ticks | Shift |
|---|---|---:|---:|---:|
| 0 | 1230 | 42 | 546 | −252 |
| 1 | 1232 | 42 | 546 | −252 |
| 2 | 3311 | 42 | 546 | −252 |
| 3 | 1302 | 84 | 1,092 | −504 |

Letter 3 sends **(Y, PC) to (1 − PC, Y)**. This gives both directions of
control on the original packet, including dependence of the next Y on the
live PC. The word `033` preserves Y and toggles PC precisely when Y is zero.
At tick 2,730 both results can be read directly at offsets 40 and 77 from
the new center. The words `30003` and `30` give the permutations `1023` and
`2013`. Starting from 0, applying them in that order returns 0. The reverse
order returns 2 at the same time.

Here are the 42 packed 19-bit commands of letter 3 in time order. Follow
them immediately with 42 copies of the clock command 280326.

```text
418906 460777 382420 336799 393984 437049 355042 457618
437353 453917 441772 514399 21798 386480 229304 362401
323129 225290 336049 36183 134151 406567 312332 354867
319246 432202 189268 103604 313845 482289 376376 351680
383036 322366 464491 288165 482967 329085 280571 26497
416745 387947
```

The search grew a beam of common command prefixes on the four packets.
It scored the first differing sites of all six packet pairs, including a
lookahead of four clock turns. This helped keep opposite inputs distinct
while bringing differences far enough left to change Y. Only the resulting
word enters the proof. Each command passes the cut-10 shielding check for
both possible leading bits and all 128 possible seven-bit continuations.
Certified one- and three-tick steps recover the output packet with at least
102 known sites on every input. The unread tape and cells beyond the
initial packet are arbitrary.

## Uniform compiler and two-counter schedule

Exact-cost dynamic programming starts with the identity at cost zero.
A layer appends one letter to each map from the appropriate previous
layer, charging two units for letter 3 and one for the other letters.
Layer 12 contains all 256 maps, including the identity and all 24
permutations. Lean verifies the actual program for every map and every
starting packet. The theorem `Live.automaton` applies this to any finite
input stream and arbitrary four-state transition function.

Each source lap with X positive decrements X and advances the schedule
index. If Y exceeds 1 it also decrements Y and preserves PC. Otherwise
it applies the selected four-entry table. A lap takes 1,638 ticks above
the bottom or 8,736 ticks at the bottom, including the marker header.
When X reaches zero the exit test selects any subset of the four pairs
(nonzero Y, PC). The full board uses a finite patch, an alternating left
background, zeros on the right and the same fixed 137-cell alarm as the
branch machine.

This is a restricted two-counter machine. The initial X and Y may be
arbitrarily large. X only counts down, Y never exceeds max(initial Y, 1),
and the schedule index advances unconditionally. The live bit can control
Y at the bottom, but unbounded conditional growth remains open.

## Check the proof and replay the board

```sh
lake build Rule30.TwoFeedbackCrossChoice
python3 -m unittest discover -s tests -p 'test_two_feedback_cross.py'
python3 -m research two_feedback_cross 1 1 0 1302
python3 -m research two_feedback_cross 1 1 0 1302 --force 0 1
```

The first replay reaches Y=1, PC=1 at tick 8,736 and fires once at
tick 28,227. In the second replay, a single inversion one tick after
launch at center + 56 sets the PC input of the first transfer to 1.
The same tape reaches Y=0, PC=1 at tick 8,736 and never fires.
The intervention is an independent test of the causal connection.

The Lean namespace is `Rule30.Two.Feedback.Control.Cross`. The main results
are `transfer`, `feedback`, `compiler`, `Live.route`, `Live.toggle`,
`Live.automaton`, `simulation`, `independent`, `correct`, `pulse` and
`any_test`. The last theorem handles an inversion at any source test,
including the last. Python recomputes the full compiler table and compares
it and the 42 commands directly with the Lean source.
