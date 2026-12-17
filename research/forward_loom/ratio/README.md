# First marked head as the sole trigger on a nonregular promise

Import `Rule30.ForwardLoomRatioCut` and use
`Rule30.SparseTag.Ratio`. For every positive integer u consider
the equally long sparse frame inputs

    U^(3u) D U^u E       positive
    U^(2u) D U^(2u) E    negative

The notation uses raw fourteen-bit frames with their single ones
at indices 7, 1 and 10 for U, D and E. Both words have length
N = 56u+28 and exactly the same multiset of frames. The internal
D moves across u U frames. Lean writes `raw n true` and
`raw n false` with u = n+1.

**Every positive input has its genuine first marked Queue head
at the physical contact. Erasing that cell alone prevents every
alarm.** Every negative input runs forever without a mark. At the
same sample time the negative input has no complete nonempty parse
at any address. Flipping its one pin produces a unique report.
The detector checks the same 65-bit word at sites −64 through 0
at every ordinary Rule 30 tick.

## Why the promise matters

No regular language separates the two cases. This remains true
for u restricted to multiples of any fixed positive integer, so
one may require arbitrarily many silent full generated passes.
For any proposed finite scanner, choose a multiple k such that
every positive multiple of k U frames reaches the same state.
After reading D choose such a multiple again for that new state.
A joint multiple u gives identical final states on the two words.
See `collision`, `nonregular` and `inseparable`.

The promise gives just two tapes at each length. This result
does not extend to arbitrary pairs of run lengths. In particular,
a separate length-aware reader could inspect the raw delimiter
position. The receiver script does not inspect that position.
The complete raw word enters through the installed Queue clock
and the past boundary pairs used in the inverse construction.

## First mark and phase

Write u = 2^d a with a odd and r = (a−1)/2. The positive input
runs its raw sweep and then d+1 full generated passes with no
mark. After d halvings the two U counts are 3a and a. Halving
once more leaves 3r+1 and r. These have opposite parity so the E
now reaches phase zero. After its three leading zeros the first
marked command and live tape are

    i = 112u − 14a + 14d + 45
    v = 1000 U^floor((3r+1)/2) D U^ceil(r/2)

Here U and D denote seven-bit generated symbols. `walk` and
`marked` prove this path and the absence of any earlier mark.
For u = 8 the first marked command is 969 after four full
generated passes, and the tape is 10000100000.

For **both** inputs, the installer uses the reference word with
arms 3u and u. The sample age and launch gap are

    z = launch(3i,v) − launch(0,reference)
    Δ = 2^(84u) · 4194288 · (2^(42u) − 1).

The negative raw launch exceeds the reference by Δ. A common
phase on tap 3i+1 gives a literal one at the reference and a
zero on the other input. Every parameter of the station, including
the calibration and its single test, uses N alone. `fixed` proves
the inverse installer can use an arbitrary dummy row at release.
It uses earlier eastern pairs, which can differ on the two
inputs. No reader supplies a contact bit or runs the cyclic tag
system to decide the release time.

## Physical geometry

The non-guard script is exactly one test for true. With reserve
R = `Duel.budget N` there are 2R+1 tests, no turns and threshold
R. The stationary geometry and contact time are

    p = 1165 + 24732(2R+1)
    t = 2^28 z
    T = 1085 + 80163(2R+1) + 4203R.

`actual`, `onTime`, `trigger`, `markedVeto` and `exact` locate
the head at p at time t, a copy at site 612 at time t+T+612,
and the sole possible report at t+T+1224. `edgeEdit` also tests
a flip of the copy. One neighboring change a tick before t
reverses both eventual outcomes.

`same` proves equality of the two entire release rows below p.
`universal` proves that any row agreeing there gives exactly the
same detector history as prescribed by its own cell at p, with
the remaining eastern half-line wholly arbitrary. This rules
out a bypass through a separate input-dependent comparison.

`initialized` supplies positive-duration simulation. `moving`
and `observer` verify the Queue launches and external reader
on that orbit. The ordinary detector makes no reader calls.
The length-dependent placement is enormous, and this still
schedules one contact in a decidable system. Universality
remains open.

Run `python -m research forward_loom_ratio 476` for the example above.
The tests check actual source steps, timing, ranks and residue
exclusion for u from 1 through 25. The physical all-time results
are proved in Lean.
