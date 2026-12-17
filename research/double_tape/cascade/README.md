# An arbitrary-width borrow chain driven by a geometric zero

[The Lean construction](../../../Rule30/DoubleTapeCascadePair.lean) accepts
three arbitrary natural numbers l, n and b. On one Rule 30 row, the
first two magnitudes are distances to markers. The third occupies a
finite sequence of base-four digits. No bound on the digit count is
fixed in advance.

At checkpoint m, for every `0 ≤ m ≤ n`, the spatial magnitudes are
`l+m` and `n−m`. The body opens with b. If `m < n` every digit holds,
and at the next checkpoint the whole input interface is ready again.
At `m = n` a physical pulse launches a decrement. For positive b the
result is b−1. For zero b the k digits wrap to `4^k−1` and the final
borrow is true. That borrow is a **single raw joint-zero signal**.

The digit openings and closings are staggered. Each pair of cells is
read and updated in its own eight-tick interval. The terminal event
has no proved successor that reloads the result as a new operand.
The direction of the geometric transfer is fixed. A general
two-counter instruction loop still needs those two capabilities.

## A uniform two-bit operation

Work in a frame where ray j at tick t is physical cell j+t. A stage
uses local rays 0 through 17. Pack the first sixteen bits with ray 0
least significant. For any digit d from 0 to 3 load

```
word(d) = 4882 + 64·(d mod 2) + 8·floor(d/2).
```

The helper bits are fixed. Ray 6 holds the low bit, ray 3 the high bit,
ray 16 the incoming command q, and ray 17 a one. After eight ticks,
[Stage.run](../../../Rule30/DoubleTapeCascadeGate.lean) guarantees all three
effects below regardless of material outside this region.

| Physical output | Value |
| --- | --- |
| Same pair, rays 6 and 3 | `(d−q) mod 4` |
| Ray 0 | `q AND [d=0]` |
| Ray 1 | 1 |

The last two cells are **exactly** the next stage's command and guard.
Successive stages are 16 rays apart. The output of each gate is used
directly by the next, without resetting any cells. The terminal pulse
can travel arbitrarily many such stages.

## Why a common input works for both commands

Suppose the current command is ray j. At the next handoff every site
i strictly below j−16 depends only on the initial interval
`[i, i+16]`, which ends below j. This is the key to composing the
stages. Prepare the next sixteen-cell word and the rest of the lower
body by triangular inversion. In descending ray order, the value at
i after eight ticks is its initial value XOR a function of the already
chosen higher neighbors. Choosing this initial bit realizes the
desired target cell exactly.

[compile.train](../../../Rule30/DoubleTapeCascadeLoad.lean) does this recursively
for any list of digits. The inverse prepares data at their opening
times. The compiler takes no command or future borrow sequence as
input. It depends on the operand digits, including their effects on
later preparation. `start.compare` proves that the same 16k body cells
serve both branches. The two initial rows differ in just their command
bit.

[Train.correct](../../../Rule30/DoubleTapeCascade.lean) sums the physical digit
equations. For input q, physical final borrow r and k digits, the
measured result C obeys

```
r = q AND [b=0]       C + q = b + 4^k · r.
```

With complemented digits the same hardware increments, with overflow
in the corresponding case. [Train.intervene](../../../Rule30/DoubleTapeCascadeSwitch.lean)
allows setting just the command of any later stage to either value.
The remaining operand opens unchanged and its whole suffix follows
the forced command. In particular, if that suffix is zero, the
forced bit reaches the terminal cell unchanged.

## Autonomous trigger and absolute coordinates

Choose `k ≥ 1` with `b < 4^k`, and `w ≥ l`. The smallest such k is
`floor(log₂(b)/2)+1`, taking k=1 at zero. Define

```
d = 16(k−1)
K = 128 · 4^floor(d/3) · 2^(d mod 3)
T = 2020K
o = 202(Kw+1) + 16k.
```

The left marker clears site `200+202Kl`. The body occupies physical
sites `o+200−16k` through `o+199` on the initial row. One inverse
tick aligns its first opening with the detector. The right marker
clears site `o+202+1818Kn`. Changing n moves this endpoint without
changing the body. The two geometric interfaces also admit independent
one-cell shortening at any restored checkpoint.

For `t = Tm` the [absolute detector theorem](../../../Rule30/DoubleTapeCascadeSize.lean)
gives the following unprocessed Rule 30 cells.

| Tick | Physical site | Value |
| --- | --- | --- |
| t | 200 | `[l+m ≠ 0]` |
| t+1 | o+t+201 | `[m=n]` |
| t+1+8k | o+t+201−8k | `[m=n AND b=0]` |

[The first digit certificate](../../../Rule30/DoubleTapeCascadeClock.lean) gives
a 51,712-tick return on the undisturbed upper region. Its fivefold
multiple aligns with the geometric transfer clock. For each further
three lower rays the [even return theorem](../../../Rule30/DoubleTapeEven.lean)
needs at most four repetitions. This gives the sufficient period T.
At minimal width, `period.bound` proves
`T ≤ 258560 · max(b,1)^6`. The [timer proof](../../../Rule30/DoubleTapeCascadeTimer.lean)
shows that the endpoint leaves the program undisturbed through the
first zero sample.

## Reproduction

```sh
lake build Rule30.DoubleTapeCascadeSize
python3 -B -m unittest discover -s tests -p 'test_double_tape_cascade.py'
python3 -m research double_tape_cascade 0 1 0 --full
python3 -m research double_tape_cascade 0 0 12345678901234567890
```

The first example follows the complete orbit including the 258,560
ticks between checkpoints. It observes a hold of zero, followed by
wrap to three and a terminal one. The second replays a 32-digit
decrement from a sparse initial row. The default mode runs the first
opening only. Full geometric periods grow quickly, so `--full` is
practical for one digit and small distances. Tests include a 64-digit
chain, each intervention on a 12-digit all-zero operand, and direct
physical-site comparisons against the independent orbit sampler.
