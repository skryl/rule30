# All five-state updates and a 26-tick path test

The eight-cell [five-state packet](../../two_feedback/five/README.md) supports
every function from its five values to themselves. Each of the
**3,125 functions takes exactly 130 ticks**, shifts the reference site
60 cells left and leaves the unread commands intact. Many-to-one
updates let the packet discard a failed guess or hold a success bit
regardless of later guesses.

## A complete register library

A key is a pair of 19-bit commands, each consuming 13 ticks. Its
second command is always 140453. Each output string lists the images
of states 0, 1, 2, 3, 4 in order.

| Key | First command | Outputs |
| ---: | ---: | --- |
| 0 | 136046 | 04321 |
| 1 | 140453 | 23401 |
| 2 | 170973 | 43012 |
| 3 | 495631 | 34012 |
| 4 | 498265 | 22130 |
| 5 | 434273 | 40412 |
| 6 | 455382 | 13234 |
| 7 | 225575 | 12243 |
| 8 | 137319 | 13004 |

[The packet proof](../../../Rule30/TwoFiveMaps.lean) checks the two physical
turns for all 45 cases, allowing arbitrary material to the right
of the eight cells. The shielding check protects the complete unread
tape to the left. The [search](two_five_maps.py) starts at identity
and appends all nine keys, retaining one word per transformation
at each exact length. The successive layer sizes are 1, 9, 75, 576,
2,414 and 3,125.

[The library](../../../Rule30/TwoFiveLibrary.lean) stores the last layer as
125 groups of 25 base-nine codes. Lean checks every code by applying
each of its keys to every starting state. A separate lemma equates
the packed lookup with the packet transfer. The search is dispensable
for verification. [Device.trajectory](../../../Rule30/TwoFiveDevice.lean)
composes any finite sequence of the resulting maps. One can interleave
them with the original 39-tick single-bit choices.

## One raw test per counter condition

The [quadratic path verifier](../../two_reach/pool/README.md) has one conjunction
per compatible path. We can evaluate this disjunction directly with
three states. State 4 is a possible path, 3 is a failed path and 0
means some path already succeeded. At tick 26k the raw site at offset
2 from the packet reference means success, offset 7 means still
testing a possible path, and offset −1 supplies the next literal.

| First command | Literal | Images of states 0, 4, 3 |
| ---: | --- | --- |
| 26602 | False | 0, 3, 3 |
| 288746 | True | 0, 4, 3 |
| 61660 | False, final test | 0, 4, 4 |
| 323804 | True, final test | 0, 0, 4 |

Again the second command is 140453. Each pair of alternative first
commands differs only in bit 18. The other 18 bits suffice to protect
the unread tape. [Latch.probe](../../../Rule30/TwoFiveLatchRun.lean) proves
that toggling this exposed bit at any test produces the exact future
alarm of the word with just that occurrence changed. Later commands
can have mixed representations on the initial row.

At the final test, a positive HALT flag wins only if all preceding
conditions were true. Otherwise state 4 starts the next path. State 0
survives every test, so the final state itself is the answer. Each
block costs exactly 26 ticks per condition, including the reset.
The [older four-state construction](../../../Rule30/TwoReachPoolGate.lean)
uses 2,184 ticks per condition and a separate join.

## Detector and resources

For L tests let n = 2L + 106 turns, including the terminal suffix.
The [station](../../../Rule30/TwoFiveStation.lean) allows any multiple of eight
padding turns d passing the strip check. Padding by d = 2048n always
suffices. The [binary encoder](../../../Rule30/TwoReachLatchInput.lean) writes
72(n+d)+8 cells beginning at −66(n+d), between alternating and blank
tails. A fixed 137-site detector fires precisely at 13(n+d)+4 when
the table halts by the chosen horizon. A negative answer rules out
all hits forever. The source interpretation and [resource proof](../../../Rule30/TwoReachLatch.lean)
hold for both the full path checks and their compressed form.

For M labels and horizon H, full paths use 2H+1 tests each. The
compressed form uses 2M+5. Both have at most
(2M²+2M+1)^M · (H+1)(H+2)/2 paths. The horizon is still an input to
the finite installer. This gives a bounded verifier for arbitrary
two-counter programs.

## Replay

```sh
lake build Rule30.TwoReachLatchInput
python3 -m research two_five_maps
python3 -m research two_reach_latch 1 2 --uncompressed
python3 -m research two_reach_latch 1 2 --uncompressed --flip 134
python3 -m research two_reach_latch 2 2 --uncompressed
python3 -m unittest discover -s tests -p 'test_two_five_maps.py'
python3 -m unittest discover -s tests -p 'test_two_reach_latch.py'
```

The two-label example loops on a successful X decrement and halts
on its zero exit. For H = 2 there are 81 compatible paths and 405
full tests. From X = 1 the packet first enters state 0 after 135 tests
and stays there for the next 270 tests. The alarm fires at tick 25,848
with the shorter checked padding. Flipping test 134, numbered from
zero, suppresses this hit. The same layout from X = 2 also stays
silent. The Python replay evolves one cone from launch through the
terminal exclusion window. The all-time result uses the Lean proof.
