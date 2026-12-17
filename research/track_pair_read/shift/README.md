# A shift control for the three-cell walk

The [three-cell walk](../../track_flag/walk/README.md) has a property that the
[earlier example](../control/README.md) lacked. Keep the input,
clock, positions, detector and initial state exactly the same. Replace
Rule 30 by the right shift, Rule 240. On every input the detector then
becomes permanently silent after a computable time.

Every sufficiently late Rule 30 report instead has the exact shape
**011**. Its entire three-cell stencil lies west of the whole translated
tape in the right-shift control. This separates the two dynamics. It leaves
open the computational contribution of the externally addressed path.

## Why the distinction holds

The address \(x(t)\) only stays or advances by one. The moving offset
\(x(t)-t\) never increases and eventually passes every fixed negative
integer. The right shift shows the original bit at coordinate \(x(t)-t\).
On either eight-rule compiler the two tails are zero. If \(A\) is the
preparation time, the initial patch starts at \(-2A\). From
\(P\,2^{16(A+2)}\) onward even the rightmost tap is strictly west of
\(-2A\) in moving coordinates.

* [Shift.answer](../../../Rule30/TrackPairReadShift.lean) proves that if all
  symbols from tick \(n\) onward are identical, checking the first \(n+m\)
  ticks suffices to decide *ever* reporting for any \(m\)-state machine.
  Two of the first \(m+1\) states in the constant part coincide.
* [Shift.rightShift and decideShift](../../../Rule30/TrackPairReadShiftWalk.lean)
  apply this to arbitrary finite stencils moving behind the shifted tape,
  and specifically to the arithmetic walk. This supplies a halting
  decision procedure if an effective compilation to a pure shift with
  these positions and finite-state detection were to work. The standard
  undecidability result then excludes that compilation.
* The actual reader has the stronger property
  [Shift.silent](../../../Rule30/TrackPairReadShiftWalk.lean). On an all-zero triple
  it cannot report, regardless of its prior state. It may see data
  before the cutoff. We make no general claim about earlier false hits
  on the control.
* [Shift.cm2 and twinCM](../../../Rule30/TrackPairReadShiftResult.lean) show that
  in Rule 30 the recurring reports past that cutoff are equivalent to
  termination of either universal source. [Shift.shape](../../../Rule30/TrackPairReadShiftTriple.lean)
  identifies the entire triple at every genuine report. At the start of
  a winning trial, a blank interval lies directly west of the high at
  moving site −2. Each update advances the front by two moving sites and
  places a second high immediately behind it. The triple at the close
  is therefore 011. An isolated occurrence of 011 does not suffice.

## Replaying a nonempty trial

```sh
make orbit_fast
python -m research track_pair_read_shift
python -m unittest -v tests.python.track_pair_read.test_track_pair_read_shift
```

Take the table with one empty appendant and propose the one-symbol
history `0`. Here \(P=32\), the epoch is 168,960, and the quiet interval
has length 675,844. Starting six ticks before the trial and ending sixteen
ticks after its close gives **675,867 ordinary consecutive observations**
in each replay.

| Input | Quiet pairs in the interval | Closing Rule 30 triple | Rule 30 reports | Shift triple | Shift reports |
|---|---:|---|---:|---|---:|
| `0` | 675,844 | `011` | 1 | `000` | 0 |
| `1` | 675,798 | `000` | 0 | `000` | 0 |

Both inputs eventually halt. The second is the wrong input for this
particular history. Its quiet interval fails at 46 ticks.

The absolute clock is much too large to replay from tick zero. The
[window proof](../../../Rule30/TrackPairReadShiftReplay.lean) shows how to replace
the initial suffix by one with the same moving-frame phase, then recover
the six preceding ticks uniquely from a blank eastern tail. It covers
every sampled bit through the final sixteen ticks for all nonnegative
reset residues. The script checks the inverse, reads the local rays, and
evolves all successive states directly. It starts a local reader just
before the opening. The separate all-time Lean theorem handles the
continuous reader and its state before this window.
