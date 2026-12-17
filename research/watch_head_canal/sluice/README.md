# Canal Sluice

One fixed cyclic tag table admits arbitrarily many actual writes and
misses before a generated mark. A single Rule 30 cell at that launch
controls the entire subsequent history of a fixed detector. For a
prefix of length `m`, the positive examples have `m+1` different first
marked command indices and `2^m` different contact times and sites.
They all use the same release pin, release tick and final report tick.

The key limitation is in the installer. It uses the prefix to compute
one candidate address and time. It reserves a path for that contact
even on inputs that exhaust before reaching it. It does not have an
open-ended search for the first mark in a general tag computation.

## The source and its generated head

Use the fixed table `(0000, 1, 01010, ε)` with phase 3 marked on a 1.
For any binary prefix `x`, encode each bit `b` as four tape symbols
`b000` and finish with `00c`. Let `m` be the prefix length and `w`
its number of ones.

Every selected phase-0 symbol appends four zeroes. After the end of
the initial tape and all these extra laps, the state at command
`4(m+w)+3` is phase 3 with one of two tapes.

* For `c=0` it is empty. No mark has occurred and the detector
  stays silent forever.
* For `c=1` the tape is `01010`. The first marked command occurs
  twelve commands later, at `K=4(m+w)+15`.

The phase-2 write at `K−9` produces the second-generation head.
At that point the tape reads `100000`. One command later it reads
`00000` followed by the new `01010`. After eight more commands the
marked tape is `101`. The first bit is the fourth symbol of the
new child. Each earlier phase-3 inspection was a genuine miss.

## A protected path

The underlying Fast clock has period 1024 and the raw appendant
shape is `[4,1,5,0]`. Write `E` for the launch rank at address zero
of the input with the same prefix and a 1 in the final position.
The following formulas apply to both settings of the final bit.

| Quantity | Value |
|---|---|
| Candidate tick U | `1024 (423 × 2^(3K) − E)` |
| Release tick T | `2^(24m+65)` |
| Travel time D | `T−U` |
| Release site P | `26185 + 49464 T` |
| Contact site A | `P+D` |
| Only possible report tick | `83426 + 164530 T` |

For each length the receiver is one idle orbit derived from Loom's
balanced station with a blank eastern half. To install an input,
translate its raw clock so the moving tap of rank `3K+1` crosses
`A` at tick `U`. Solve backwards from the idle receiver at that date
using the prior right-hand clock boundary. The only terminal row
given to `attach` is the idle orbit. The initial row is finite data
between a period-143 western tail and a blank eastern tail. Both ends
of the data interval depend on length alone.

On tick `U`, the entire field strictly west of `A` is identical
to that of the idle receiver. In particular the region `[A−2D,A)`
is zero. The tap is high for the actual marked launch. With the
final bit low the tap is low, and no nonempty tape can be parsed at
any address at this date. The alignment shifts an otherwise fixed
reference clock using the rank difference `2^(12m+7)`. No choice
of sign, timing, position or terminal target depends on `c`.

Through this empty region the Rule 30 update at the advancing
boundary is `0 xor (0 or b) = b`. Thus the value on site `A−j` at
tick `U+j` equals the one contact bit for every `0 ≤ j ≤ D`.
Even if a fresh arbitrary suffix is substituted strictly to the east
on **each** of those ticks, the value at release and all lower cells
are unchanged. At release the balanced station can see only that
one bit. Its fixed 65-site detector at −64 through 0 checks every
ordinary tick and no others are required.

Flip the marked data cell at contact. Every marked moving parse
disappears on that row and the detector stays silent forever. Flip
the corresponding cell on a negative input and one report occurs.
The same reversal holds at every location during the flight and,
using the appropriate adjacent cell, one tick before launch.

## Scope and cost

The stationary detector has no phase input, clock signal or external
schedule. A placement calculation in the encoder still depends on
the prefix. In particular the number of prior writes fixes `K` and
the prefix order fixes `U`. The selected final bit changes the
ordinary raw input and the boundary history in the inverse. This does
not establish a one-bit difference in the initial physical rows.
The one-bit causal test is at the actual generated launch.

Even the shortest positive input, `001`, reaches the mark only at
tick 15,240,181,139,021,327,360. The report is at tick
6,070,085,604,894,865,054,844,386. The enormous dates reflect an
exponential clock and a long protective receiver. The result is a
proof about the autonomous orbit.

## Verification

Import `Rule30.WatchHeadCanalSluiceResult` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice`.
Use `works` for the literal encoding and stationary recognition,
`firstMarked` for the positive raw path and veto, `guarded` and
`robust` for the protected path, `earlier` for the one-tick-early
intervention, and `familyAt` for the distinct command counts and
contact dates. Theorems `geometry`, `moment` and `shortest` give
the exact numbers above.

The Python check replays the two source computations, verifies a
30-site moving Rule 30 band and runs shortened transport tests.
The full orbit and its report are covered by the Lean proof.

```sh
python -m research watch_head_canal_sluice 10
python -m unittest discover -s tests -p 'test_watch_head_canal_sluice.py'
```
