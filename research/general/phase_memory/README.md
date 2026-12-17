# A signed register with a physical exit

[Follow the register across zero](https://rule30.computer/#circuits?demo=storage&mode=signed&word=-3&t=1152)

The [ruler clock](../ruler/README.md) has a two-sided version. Each integer z,
including a negative one, has an exact row P(z) differing from fixed
periodic tails in only finitely many places. In coordinates j = x − t,
384 ticks take P(z) to P(z+1). The same row evolves for any number of
increments. No register width is fixed in advance.

A second layout couples the register to a weighted countdown. At its
first exit, the entire left half-line is the code of the signed sum.
This value can be read in two ways.

* One tap per bit suffices to decode a signed answer within a known
  magnitude bound. A physical pulse visits the low taps. An all-zero
  response at the specified sites and times means the sum is zero.
* If the final sum is nonnegative, an arbitrary follow-on program can
  receive trit 0 for zero and trit 1 for positive **at the same time
  and place for all inputs of one length**.

The countdown ends this operation. Its proof does not restore the
right-hand program for another arithmetic update on the new value.

## Try it

```sh
make orbit_fast preload_fast
python3 -m research phase_memory -- -
python3 -m research phase_memory -- +-
python3 -m research phase_memory --start -2 -- +-.
python3 -m research phase_memory --full -- +
python3 -m research phase_memory --continue-with BP -- .
python3 -m research phase_memory --continue-with BP -- +
```

Use `--all` to inspect every launch. The default layout uses a short
register with enough bits for the answer. Intermediate values there are
read modulo a power of two. The `--full` and `--continue-with` layouts
start with the full signed register. The replay uses only ordinary
Rule 30 between tick zero and every listed sample.

| Sign word | Initial addend | Exit tick | Signed answer | Tap responses |
| --- | ---: | ---: | ---: | --- |
| `-` | 0 | 13,824 | −1 | `10` |
| `+` | 0 | 14,592 | 1 | `11` |
| `+-` | 0 | 28,032 | 0 | `000` |
| `+-.` | −2 | 41,856 | −2 | `0101` |

The response string is a **zero test**. The signed answer comes from
a different observation at the exact exit, using the raw register cells.

## Why the clock has a past

Put B tiles to the left of the cut at zero. To its right put
`000010001110000111000111111` and more B tiles. The 27 cells
begin in the third 12-tick stage of the countdown clock. The entire
right half returns every 384 ticks. This is P(0).

One moving-frame step sends cell j to its value XOR the OR of cells j+1
and j+2. The prescribed right-hand clock therefore gives a unique
predecessor on the left by a right-to-left scan. Why should the inverse
of a finite patch still be finite? An output block 010 forces the first
cell of its predecessor to be 1. That 1 makes the preceding site's OR
equal to 1 as well. We can then recover every earlier site using only
the output to the left of the block. Each of the twelve temporal phases
of the B background has such a block in every aligned tile.

Consequently a single inverse step needs at most 22 extra sites of
left padding. At phase z, all j below −8448|z| agree with B. The Python
implementation first tries a shorter inverse. A separate forward replay
checks the whole region where any error could survive. A failed check
selects the proved width.

For nonnegative z the initial trit 1 travels on B to j = −640z and all
sites farther left still agree with B. Distinct nonnegative phases
therefore differ. Advancing any two signed phases together into the
nonnegative range proves injectivity on all integers.

## Taps and activation

At phase 2^i the first change to the left of the cut is at j = −1−dᵢ.
The first ten depths are 4, 8, 9, 12, 14, 17, 18, 20, 27 and 28.
Adding 2^i times an arbitrary integer a preserves every site to the right
of this tap and toggles the tap exactly when a is odd. This holds for
positive and negative starting phases and for both signs of a. The
reason is that a rightmost difference persists in the moving frame,
so the tap relation transports backward as well as forward.

Start the decoder with r = 0. At tap i compare the observed bit with
the bit of P(r). A disagreement adds 2^i to r. After i comparisons, r
is the original integer modulo 2^i. If twice the answer's magnitude is
less than 2^i, reading r as a signed i-bit value gives the exact answer.

To prepare only i bits one may reduce the initial phase modulo 2^i,
evolve the clock forward to that phase, and keep the sites strictly
between tap i and zero. Fill the rest of the left side with B. Every
lower tap stays identical to the full layout **at every later tick**.

## Coupling the countdown

Suppose u consists of n long weighted commands, returns state 1 to
itself and takes 216n + 12h ticks. Load P(m − (18n+1)) on the left.
The right side uses 32 copies of u, a swap and fourteen short pads
with the clock advanced 36 ticks. Neither the geometry nor the initial
phase uses h. With a sign word w, n is twice its length and h is
the positive count minus the negative count.

At launches k = 0 through 18n+1+h the left side is exactly the phase
m − (18n+1) + k. The header emits the continue word until the last
launch, when it emits `000010000100100101110010011`. In particular
the value at exit is m+h. If the current phase is 2^i a, then after
the launch at tick t one physical cell performs

```
s = t + interval(d_i)
run x s (s-1-d_i) = continue XOR (a mod 2)
```

The delay depends only on depth. The first nonzero binary digit, if
one exists, causes a response different from the continue bit. For
a zero value all tested responses equal that bit. Higher responses
after the first difference have no specified meaning. This protocol
uses a moving observation window and a data-dependent exit time.

## Feeding a continuation

For r = m+h ≥ 0 put D = 14|m| + 276n + 16. Place a weighted continuation
with its right edge at j = −640D in the initial row. This leaves enough
B padding to protect its entire tape until exit. At exit, r = 0 exposes
trit 0 at the cut. For r > 0, trit 1 is already at j = −640r. In both
cases the trit has D−r blocks of 32 B tiles left to travel. Arrival
therefore occurs at tick 384(18n+1+D−m), at physical site t−640D,
independently of h.

For the one-letter words `.` and `+` with m = 0, the continuation
`BP` receives its trit at tick 232,320 and site −131,200. The zero
case ends at tick 232,752 and the positive case at 232,764.

## Lean checks

| Module | Main results |
| --- | --- |
| [RulerExit](../../../Rule30/RulerExit.lean) | `synchronized`, `emitted`, `mix`, `act` |
| [PhaseMemory](../../../Rule30/PhaseMemory.lean) | `rewind`, `backward`, `moves`, `finite`, `injective`, `decode_ok` |
| [PhaseArithmetic](../../../Rule30/PhaseArithmetic.lean) | `trajectory`, `runs`, `result`, `signed` |
| [PhaseDigits](../../../Rule30/PhaseDigits.lean) | `shift`, `signedScan_ok`, `quiet_iff`, `compare`, `balanced` |
| [PhaseCompact](../../../Rule30/PhaseCompact.lean) | `wrap`, `compact_finite`, `small_runs`, `small_result` |
| [PhaseBranch](../../../Rule30/PhaseBranch.lean) | `tails`, `receives`, `execute` |

```sh
lake build Rule30.PhaseCompact Rule30.PhaseBranch
python3 -m unittest discover -s tests -p 'test_phase_memory.py'
```
