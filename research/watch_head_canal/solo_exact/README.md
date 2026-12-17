# Exactly three opportunities at a stationary clock

[Lean verifies](../../../Rule30/WatchHeadCanalSoloExactResult.lean) the following
for the fixed eight-rule interpreter and every encoded two-counter
program and starting state. Let H be the raw cyclic tag command where
the queue first empties.

* On **one sender orbit**, an external schedule samples two consecutive
  Rule 30 bits on a moving ray per command. Exactly three commands
  pass if the program halts. They are H−30, H−20 and H−10. Every other
  command fails, including the final padding and every subsequent empty
  tape. If the program runs forever, no command passes.
* For any chosen command k there is a physical receiver with a
  137-tick clock at cell zero. It breaks exactly when k passes.
  Consequently the family indexed by k has exactly three successful
  members for a halt, and none for a nonhalting input. This holds at
  every allowed receiver spacing.
* On a halting computation, installing any of the three successful
  receivers preserves all three raw successful visits on its one
  orbit. Only the selected one is connected. Every failed installation
  stays quiet for all time, even though the requested moving pair
  occurs again arbitrarily late.

The physical theorem still selects k before the run. A single
autonomous receiver accepting any of these three at unknown time
remains open. The clock break means the existence of some t where
the bits at cell zero at t and t+137 differ.

## Why the padding can now be refused

The [Trident](../solo_trident/README.md) source and the
[Track low field](../../track/singleton/README.md) are unchanged. The exact
test changes the calibration, the sampling time within the command
and the receiver word. None of these changes inspects the current
queue length or the answer.

Write f(t) for the moving reference bit at the selected rank. Its
half-period complement law is `f(t+2D) = 1−f(t)`. After removing
whole periods, the head and the length marker each contribute D to
the age. A true singleton contributes 2D. Other regular queues
contribute 0 or D.

The final short cases have a different known contribution A. Every
compiled halt comes at phase 0 modulo 8. A queue shorter than its
target must already consist of at most six zeros. Counting back from
the end leaves only these possibilities.

| Command phase | Target length | Short length | A |
| --- | --- | --- | --- |
| 2 | 10 | 6 | D / 2¹² |
| 4 | 8 | 4 | D / 2¹² |
| 6 | 10 | 2 | D / 2²⁴ |

This uses the compiled-stream hypothesis. For other command phases
the calculation takes A = D because short cases never arise there.

## Two bisections

1. Let `g(t) = f(t) XOR f(t+D)`. Since g complements at D, bisection
   finds an i with `g(i) ≠ g(i+1)`.
2. Let `E(t) = (g(t), g(t+1))`. On the grid `i+jA`, the pair starts
   at E(i) and ends at its complement at j = D/A. Bisect on equality
   to the starting pair. The result t satisfies `E(t) = E(i)` and
   `E(t+A) ≠ E(t)`. Neither bisection assumes monotonicity.
3. Write `V(t) = (f(t), f(t+1))`. At t, the pair V(t+D) must agree
   with V(t) in one coordinate because the two components of E(t)
   differ. If V(t+A) complements V(t) in both coordinates, shift t by D.
   At that orientation V(t+A) cannot still complement V(t), or the
   two XOR pairs at the old t and t+A would be equal. The agreement
   for the D offset also survives the shift.
4. Add 2D if necessary to make the first bit of V(t) high. Exactly
   the desired offset 2D now produces the pair `(0, 1−f(t+1))`. The
   other offsets 0, D and A all fail. Two fixed [receiver words](../solo_triple/README.md)
   suffice, selected by the expected second bit.

The calibrated phase is below 5D. Aligning it with the actual command
opening costs fewer than 9D ticks inside a window longer than 64D.
The sample at time T is followed by a second one at T+1 one site
farther east. The Rule 30 cells that determine it are already
available at T. The station is installed on the west side and
preserves the moving ray at all times.

## Verification

- [Moving the boundary](../../../Rule30/WatchHeadCanalSoloExactBoundary.lean),
  [orientation](../../../Rule30/WatchHeadCanalSoloExactOrient.lean)
  and [pair rejection](../../../Rule30/WatchHeadCanalSoloExactCode.lean).
- [Time budget](../../../Rule30/WatchHeadCanalSoloExactClock.lean),
  [actual sender](../../../Rule30/WatchHeadCanalSoloExactOrbit.lean),
  [padding arithmetic](../../../Rule30/WatchHeadCanalSoloExactPadding.lean)
  and [the exact test](../../../Rule30/WatchHeadCanalSoloExactTruth.lean).
- [Installation](../../../Rule30/WatchHeadCanalSoloExactBoard.lean),
  [one-orbit visits](../../../Rule30/WatchHeadCanalSoloExactSequence.lean)
  and [fixed interpreter](../../../Rule30/WatchHeadCanalSoloExactResult.lean).

```sh
make orbit_fast
python -m research watch_head_canal_solo_exact
python -m unittest discover -s tests -p 'test_watch_head_canal_solo_exact.py'
lake build Rule30.WatchHeadCanalSoloExactResult
```

The full-size example checks age classes symbolically. With payload
`00100` and input `00000`, commands 170, 180 and 190 pass at rank
601. The short cases 194, 196 and 198 fail. A separate reduced
physical clock has no Track header. Four installations differing in
the incoming phase give `11`, `01`, `10` and `00` at tick 54.
Only `00` is accepted. It first breaks the clock at tick 16537.
The other orbits later present `00` at ticks 102, 94 and 101
respectively. The all-time guarantees come from Lean.
