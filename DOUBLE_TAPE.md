# Two spatial counters and a live zero-controlled write

[Rule30/DoubleTape.lean](Rule30/DoubleTape.lean) proves a transfer loop on
two arbitrary natural numbers. A zero test feeds a Toffoli gate, and the
gate output can drive a second write using an accumulator that changes
on every iteration. A separate launch makes one automatic reversal.

The incoming count bounds the number of iterations in the first loop.
There is no proof of an arbitrary two-counter program, repeated reversals,
or a stationary halting signal. The one-cell changes during replay are
optional interventions.

## Loading just three cells

Use the period-101 [Compass stock](Rule30/CompassStock.lean). Site `j` at
time zero is bit `(95+j) mod 101` of `863665196630573900275863889223`,
least significant bit first. Choose any natural `w ≥ a` and write
`o = 233 + 202w`. Theorem `literal` identifies the entire initial row.

| Physical site | Change | Meaning |
|---|---|---|
| `200 + 202a` | 1 → 0 | left marker |
| `o − 1` | 0 → 1 | command |
| `o + 1684 + 1818b` | 1 → 0 | right marker |

The construction uses no inversion or schedule of future zeros. At fixed
spacing the two inputs move only their respective markers. For every
`0 ≤ i ≤ b`, put `t = 2020i` and `j = o + t`. Theorem `machine` gives
both registers on the same orbit at tick `t`.

| Counter | Probe | Distance to first departure from stock | Probe value |
|---|---|---|---|
| A | `200` | `202(a+i)` | `[a+i ≠ 0]` |
| B | `j + 1684` | `1818(b−i)` | `[i < b]` |

Both intervals run rightward. Their first expected stock bit has phase
93 and value 1. An endpoint has value 0. The markers advance 202
physical sites per transfer while B's probe advances 2020. A's probe
stays put. The proofs use the actual gaps, including every intervening
cell. Theorem `Bank.grow` continues A's growth for every natural number
of periods, even after B has reached zero.

## Three consecutive physical writes

Let `z = [B ≠ 0]`. At tick `t + 1870` the three sites
`j + 1869` through `j + 1871` contain `1, 0, z`. One Rule 30 update
writes `!z` to `j + 1870`. This is the first positive zero report
among the specified checkpoints precisely when `i = b`.

For theorem `toffoli`, load `P, !R` at `o − 3, o − 2` in addition to
the three changes above. Both data bits return unchanged relative to
the moving command at each checkpoint, for arbitrary `b`. At tick
`t + 1870` the six raw bits starting at `j + 1867` are
`P, R, 1, 0, z, 1`. Two ticks later the pair at `j + 1869, j + 1870`
is `P XOR (R AND z), R`. In particular, the live positive bit selects
whether the first operand is changed by the second.

Theorem `parity` fixes `R = 1` and adds `S, !P` at `o − 5, o − 4`.
Write `q = S XOR (i mod 2)`. Every positive iteration complements the
saved bit on the fifth ray. These measurements use one unmodified orbit.

| Tick | First physical site | Consecutive raw bits |
|---|---|---|
| `t` | `j − 5` | `q, !P, P, 0` |
| `t + 1871` | `j + 1870` | `!z` |
| `t + 1872` | `j + 1867` | `!q, 0, P XOR z` |
| `t + 1873` | `j + 1868` | `q XOR P XOR !z` |

The last row is a Rule 30 write directly from the preceding neighborhood.
At the first zero it incorporates the parity of the original unbounded
count. The following checkpoint is certified only after a positive test.
The proof of the gate uses a ten-tick moving cut near the marker and a
periodic two- or four-bit calculation on the command's lower neighbors.
The upper tail beyond the incoming head is unrestricted.

## Replacement and an obstruction to feedback

`Registers.leftWrite` and `Registers.rightWrite` are valid at any
checkpoint with the stated register invariant. For a smaller requested
value `d`, clear the candidate endpoint at `200 + 202d` or
`j + 1684 + 1818d`. The old marker remains in the row. The new
configuration still satisfies the joint register invariant and the
other magnitude is unchanged. In particular, `Registers.reset` shows
that clearing the high B probe reverses the later physical zero report.

Theorem `obstruction` compares two direct launches with the same A
and spacing and B equal to 0 or 1. They write different zero reports,
yet their entire histories agree inside the expanding region

```
site ≤ 189 + 202a + floor(tick / 10).
```

This excludes feedback through a detector confined to that region.
A continuation could instead seek a fresh writable boundary on the
command side of the advancing marker. It would need to convert the
observed write into the next valid moving register automatically.

## One reversal on a different launch

Theorems `independent`, `outward`, `turn`, `return_pair` and `growing`
use the existing Compass preparation. The left material is generated
from `9a` zero cards and just two consecutive switch cards. The right
half starts with Compass magnitude `9b + 12`. The inputs occupy separate
halves. The left tail returns to stock and the right tail is blank.

* At tick `7380r` for `r ≤ a`, the base is `−1080r`. From one site
  below the base, the left gap has length `8460(a−r)` measured leftward.
  From site `base + 2422`, the right gap has length `1818(b+r)`.
  The inverted left flag appears at `base − 117` after 820 more ticks.
* At `7380a + 820 + 2020k` the new hub is fixed at `−1080a − 120`.
  Its Compass record holds `k` and the right gap at
  `hub + 2624 + 2020k` holds `a+b−k` through the first return zero.
  A's flag at `hub + 3` is now active high. B's flag remains active low.

The same upper marker survives the turn. Its arrival controls the
return write, independently of the lower front's continued growth.

## Replay and verification

```sh
lake build Rule30.DoubleTape
python3 -B -m unittest discover -s tests -p test_double_tape.py -v
python3 double_tape.py 1 3 --data 1 1
python3 double_tape.py 1 3 --accumulator 0 0
python3 double_tape.py 1 2 --sweep
```

[double_tape.py](double_tape.py) measures the first actual stock
disagreements and samples the gates from evolved rows. For a one-cell
intervention, `replay(1, 3, data=(1, 1), edit=(1, "right", 0))`
clears the B probe at tick 2020. The independent cone test also checks
the raw samples before and after such a change.
