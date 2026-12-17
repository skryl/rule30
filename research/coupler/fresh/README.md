# Writing a raw sample back to a live register

A single generated bit and a second input cell can supply both operands
of the next [Duo](../../moving_reel/march_duo/README.md) instruction. The raw bit
may come from either a masked gate or a deep storage read. A common
western program handles both values of the bit and restores the full
subsequent program.

## One physical input

Count sites east from zero, with the lowest numbered site the low bit.
At the cut, place a twenty-cell pad at sites 0 through 19. Let site 20
carry the raw sample `b`. Every cell farther east is unrestricted.

| Mode | Pad with control `d` | Control site | New pair |
| --- | --- | --- | --- |
| Direct | `0x61908 + 512 d` | 9 | `(b, d)` |
| Mixed | `0x7e820 + 1024 d` | 10 | `(b XOR d, NOT d)` |

After three KEEP passes, at tick 78, the new Duo word begins 39 sites
west of the cut. Its entire western half is the chosen continuation.
[Fresh.accept](../../../Rule30/CouplerFresh.lean) checks all eight transfers in
the kernel. The theorem `influence` treats changing just site 20 as a
diagnostic. It reverses exactly the first output bit in either mode.

## Two ways to produce the sample

* [Fresh.round](../../../Rule30/CouplerFreshMask.lean) executes an arbitrary
  two-input function `f` from an active pair `(a,b)`. A six-tick scan
  of the [masked relay](../../march/mask/README.md) puts `f(a,b) XOR v` directly
  at the raw input. The pad bit `d` is independent of `v`. With a delay
  of `n` storage cycles the sample is at site `−283−26n` at tick
  `622+52n`. The next pair begins at `−342−26n` at tick `700+52n`.
* [Fresh.deep](../../../Rule30/CouplerFreshResult.lean) applies the
  [archive](../archive_alarm/README.md) separation argument. For every
  requested depth `w` and minimum age, two generated records with the
  same three logical bits and at least `w` identical eastern cells
  admit the same western reader. They first disagree at site −1 after
  a common delay `t > w` from their respective cuts. That very cell
  becomes input 20 above, at an origin of −21. Their new Duo pairs
  at −60 differ in exactly the first bit. All earlier eastern KEEP
  records and the raw trace through the sample are preserved by the
  [initial preparation](../../../Rule30/CouplerFreshSocket.lean).

In the archive case, choose [Pack](../../moving_reel/march_pack/README.md) as the
continuation. For a result pair `(x,y)`, a third command bit `e` yields
the active Triple `(e, NOT y, NOT x)` at site −162 exactly 241 ticks
after the distinguishing sample. The theorem `returned` proves this
word recurs after every pair of KEEP passes, 52 ticks later and 26
sites farther west.

The archive reader still depends on the pair of histories. The common
delay is selected before execution. A controller able to read and
rewrite arbitrary records on demand remains open.

## Independent replay

[The simulator](coupler_fresh.py) compiles finite light cones and
checks samples, Duo words and Triple words directly in ordinary Rule 30.
The optional flip occurs only in the separate causal test.

For seed `(0,1,0)`, ages 122 and 144 agree on 1,762 eastern cells. Their
first samples at delay 7,554 are 0 and 1 respectively. In mixed mode
with `d=0, e=1` the stored Triples are `101` and `100`. Native AVX-512
replay confirmed all 129 checks from the first write through 128 holds
and the reversed results in the edited controls.

```sh
lake build Rule30.CouplerFreshResult
python3 -m unittest discover -s tests -p test_coupler_fresh.py
python3 - <<'PY'
from research.coupler.fresh.coupler_fresh import compile_pair, store
w = compile_pair((0, 1, 0), 122, 144, 1, 0, 1, 128)
print(w.depth, w.delay, w.bits, store(w), store(w, flip=True))
PY
```
