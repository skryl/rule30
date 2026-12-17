# Trident samples three queue classes in two ticks

At a chosen eight-rule [Track](../../track/singleton/README.md) command, a pair
of consecutive samples on one moving ray reports the sum of two bits.
One is the front bit. The other says whether a nonempty queue has
exactly the current target length. Any of the eight Boolean functions
of this sum can break the 137-tick clock at cell zero.

The clock can reject complete copies arriving later. The theorem
still requires an installer to choose the command index in advance.
Only one visit is connected to the receiver.

## What is measured

Write `k` for the raw command and `n` for its current tape length.
The target length `g` is 10 at phases 2 and 6, 8 at phase 4 and zero
elsewhere. For every command with `n ≥ g` or `n = 0`, let

```
m = front bit + [0 < g = n]
```

An empty tape has front bit zero. The other cases `0 < n < g` can
occur only in the final six padding commands. No class is claimed
there. The head and tail marker share the same weight, so their two
ways to give class 1 remain indistinguishable.

At time `T` and site `j` take bit `x`. One raw tick later take bit
`y` at site `j + 1`. A calibration bit `p` depends only on the
payload and the rank. The three codes are

| Sum | Meaning | x | y |
| --- | --- | --- | --- |
| 0 | Neither bit | 0 | p |
| 1 | Exactly one bit | 0 | 1 − p |
| 2 | Exact length with high head | 1 | 1 − p |

The [Triple receiver](../solo_triple/README.md) uses the
three adjacent cells already present at time `T` that determine
this pair. Given mask `v` from 0 to 7, assign bit `m` of `v` to
the corresponding code. Give the unused code `(1,p)` the same
answer as class 2. All eight masks then have a physical implementation
for either polarity. With mask 4 the same 46-cell word works at every
rank. Its least significant bit is the westernmost cell.

## Calibration

Let `f(t)` be the reference moving ray at rank `r`. Its value
complements after `2D = P·2^r` ticks, where `P` is the reference
clock period. The raw Track header gives a power of two for `D`.
Set `g(t) = f(t) XOR f(t+D)`. Then `g(D) ≠ g(0)`. Bisection finds
consecutive values that differ, without a monotonicity assumption.
Rotate that index by zero to three multiples of `D` until the
current pair `f(t), f(t+D)` is `00`. At the next tick those two
bits differ. Taking `p = f(t+1)` gives the table above. This even
separates the unused fourth quarter.

The low field of the existing Track age contributes exactly `mD`
beyond a reference age. The full queue in its high field contributes
whole periods to this part of the orbit. From the external command
opening, wait to the next whole-period boundary of the reference
age, then advance to the calibrated phase. This takes fewer than
`8D` ticks, inside a command with more than `64D` ticks. The
extra wait uses neither the queue contents nor the outcome. Computing
the opening itself remains an external operation.

## Which copies matter

For every nonempty payload and every input satisfying Track's
`Approaches` hypothesis, suppose actual exhaustion first occurs at
raw command `H`. At every `k` with `k + 6 < H`, a separate mask-4
installation for `k` breaks the clock exactly when `k` is one of
`H−30, H−20, H−10`. All three commands have rank `3H + 1`.

Pick **any one** of these three for the physical receiver and any
truth mask. On that one unedited orbit, all three visits carry the
same entire eastern future. At each visit start on its moving ray.
For every later time offset `s ≥ 0` and spatial offset `i ≥ 0`, read
the site `s + i` cells to the right of the starting point. The answers
agree across all three visits. The chosen mask alone decides whether
the fixed oscillator breaks.

For every nonhalting input with nonempty payload, every mask-4
installation stays quiet forever. Yet within the selected live
command at least 14 later instants already reproduce the complete
eastern future of class 2 at that rank. They occur after delays

```
(2 − m) D + 4 D i,      i = 0, …, 13.
```

This is equality over all eastern offsets and future ticks, even
beyond the command boundary. A receiver seeing only this moving
region needs timing or additional context to authenticate a visit.
The proof places no restriction on what an independent western
signal can do.

For the fixed compiled two-counter interpreter the exact statement is
`halts iff there exists k with a clock break on device(k)`. The
family quantifier over installations remains essential to the claim.

## Checks

- [Bisection and orientation](../../../Rule30/WatchHeadCanalSoloTridentWave.lean),
  [calibration](../../../Rule30/WatchHeadCanalSoloTridentCalibration.lean)
  and [source transfer](../../../Rule30/WatchHeadCanalSoloTridentSample.lean).
- [Truth masks](../../../Rule30/WatchHeadCanalSoloTridentTable.lean),
  [physical installation](../../../Rule30/WatchHeadCanalSoloTridentBoard.lean)
  and [timing guarantees](../../../Rule30/WatchHeadCanalSoloTridentSound.lean).
- [Three full copies](../../../Rule30/WatchHeadCanalSoloTridentCopies.lean),
  [late aliases](../../../Rule30/WatchHeadCanalSoloTridentDecoy.lean)
  and [nonhalting exclusion and interpreter](../../../Rule30/WatchHeadCanalSoloTridentResult.lean).

```sh
make orbit_fast
python -m research watch_head_canal_solo_trident --mask 4
python -m unittest discover -s tests -p 'test_watch_head_canal_solo_trident.py'
lake build Rule30.WatchHeadCanalSoloTridentResult
```

The runner checks full Track ages symbolically. With payload
`00100` and word `00000`, class 2 appears at commands 170, 180 and
190, all at rank 601. A separate rank-four Rule 30 fixture has no
Track header. It reads `01, 00, 10` for classes 0, 1 and 2 on
three independent runs at tick 58. Mask 4 breaks the clock only on
the last run, first observed at tick 14030. The first two runs
reproduce the class-2 eastern row at ticks 74 and 66 respectively.
The all-time claims come from the Lean proofs.
