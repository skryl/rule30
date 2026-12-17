# Two spatial counters and a live zero-controlled write

[Rule30/DoubleTape.lean](../../../Rule30/DoubleTape.lean) proves a transfer loop on
two arbitrary natural numbers. A zero test feeds a Toffoli gate, and the
gate output can drive a second write using an accumulator that changes
on every iteration. A separate launch makes one automatic reversal.

The incoming count bounds the number of iterations in the first loop.
There is no proof of an arbitrary two-counter program, repeated reversals,
or a stationary halting signal. The one-cell changes during replay are
optional interventions.

## Loading just three cells

Use the period-101 [Compass stock](../../../Rule30/CompassStock.lean). Site `j` at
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

## Unbounded memory on the command side

Remove the right marker from the accumulator board. The resulting
`stream` is a fixed finite modification of the same stock. Theorem
`running` gives a growing A, a toggling accumulator, and the last
physical write for every checkpoint on this one infinite trajectory.
For any restored right marker, theorem `Incoming.sameLower` proves
agreement with this stream on **all** rays below the command origin
at every tick before `2020b + 1870`.

Theorem `binary` takes the spacing, A and the data bits before choosing
B. For each `k` compare the stream with itself after `2^k` transfers
in the frame moving right at speed one. Its rightmost difference
`r[k]` exists in the finite interval

```
200 + 202a − 1818·2^k  ≤  r[k]  <  o.
```

The lower bound follows from the moving left marker. The upper suffix
returns exactly. The first ray is the accumulator at `o − 5`, and each
subsequent ray lies strictly farther left. The
[carry-ray register](../../../Rule30/TransitFrontRegister.lean) then supplies
one new bit per doubling. At checkpoint `i` read the physical sites
`2020i + r[k]` for `0 ≤ k < n`. Each kth bit complements after
`2^k` transfers. Together the first n bits visit every n-bit word once
in each block of `2^n` transfers.

The same probes work on every finite countdown through its first zero.
At that zero, the raw word recovers `b mod 2^n` for any width n.
The bits form a permuted encoding. The decoder `Transit.Front.find`
uses the fixed stream to determine the phase. For example, with
`a = w = P = S = 0` the first three rays are 228, 223 and 221.
The first eight raw words in tap order are
`011, 111, 001, 100, 010, 110, 000, 101`.
Finding the taps and decoding the word are external observations.
Only the first tap has a proved connection to the live gate here.

## A persistent one-cell write

Theorem `increment` changes one physical site on ray `r[n]` at a chosen
checkpoint `i > 2^n` through the B zero. The delay guarantees clearance
from A. Theorem `Registers.addBit` also permits earlier writes when the
tap is already clear. For all subsequent checkpoints through B's zero
the decoded value on the first `n+1` taps is increased by `2^n` modulo
`2^(n+1)`. The earlier taps are unchanged. At every subsequent tick,
including after zero, the changed ray remains the rightmost difference
from the unedited trajectory. This arithmetic edit is an intervention.

Theorem `Registers.readModifyWrite` separately treats an autonomous
update. With `P = 0` the +1873 operation holds the saved bit on a
positive count and complements it at zero. A diagnostic one-cell
clearing of the B probe reverses the write without changing the
initial saved bit.

## Two independently initialized decrements

[DoubleTapeThird](../../../Rule30/DoubleTapeThird.lean) adds an independent
incoming register C. Choose a binary width `n`, `C < 2^n` and
`w ≥ a + 9·2^n + 9`. The second command origin is
`l = 200 + 202w − 1818·2^n − 1684`. The constructor `triple` joins
three disjoint pieces of one ordinary row.

* Below `l`, place the growing A marker on stock and the lower
  command with a saved bit.
* Between `l` and `o − 1` inclusive, take the stream with initial
  left input w at phase `2^n − C` in the moving frame. This is
  forward preparation of one interval from a fixed orbit.
* Starting at `o`, install the independent B marker on the stock.

The shifted stream's advancing boundary now approaches the lower
command. This gives C a spatial gap and a second representation
on the carry taps. The decoder negates the recovered phase modulo
`2^n`. The phase is loaded once, with no intervening edits.

Theorem `decrement` proves that at every checkpoint
`i ≤ min(B,C)` the three physical magnitudes are `a+i, B−i, C−i`.
The decoded taps also equal `C−i`. At +1871 the two command sites
report their own zeros independently, and at +1873 C controls the
lower saved-bit operation. Either spatial transfer is separately
valid through its own zero by `triple.start` and `Registers.transfer`.
The binary recovery guarantee stops at the first of the two zeros.
The two countdowns have fixed rates. Selecting which register to
modify next in response to a zero remains open.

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
python3 -m research double_tape 1 3 --data 1 1
python3 -m research double_tape 1 3 --accumulator 0 0
python3 -m research double_tape 0 10 --memory 3
python3 -m research double_tape 1 4 --decrement 3 2
python3 -m research double_tape 1 2 --sweep
```

[double_tape.py](double_tape.py) measures the first actual stock
disagreements and samples the gates from evolved rows. For a one-cell
intervention, `replay(1, 3, data=(1, 1), edit=(1, "right", 0))`
clears the B probe at tick 2020. The independent cone test also checks
the raw samples before and after such a change.
