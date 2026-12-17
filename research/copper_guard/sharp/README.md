# Exact eastern latency for a Wicket

Watch adjacent Rule 30 sites i−1 and i. A [ready Wicket](../../coupler/wicket/README.md)
is at an unknown a with **3 ≤ i−a ≤ N**. Its eastern continuation
is unrestricted. Apply one fixed test to every sliding window.
No input supplies the phase, location or firing time T.

| Initial condition | Number of samples | First report |
| --- | ---: | ---: |
| Any ready state | N+4 | T+N+3 |
| First visit high, N ≥ 4 | N+8 | T+N−4 |

If there is no low at any visit, each applicable detector stays silent
forever. The second test starts eleven samples earlier relative to the
event. It therefore uses a longer history yet reports seven ticks sooner.

## Recognizing a visit

At each possible gate b check for `01` at b and b+1 and compare
every cell from i−N−4 through b−1 to the Flare medium expected
west of that gate. During a quiet round this identifies exactly the
true gate and only at the start of the round. The proof tests the
allowed [eight-site windows](../../../Rule30/CouplerWicket.lean). A candidate
farther west would put a forbidden six-bit word in Flare. A candidate
close by fails the [local test](../../../Rule30/CopperGuardSharpNear.lean)
unless it is the authentic start. One farther east would put a
[twelve-cell Flare segment](../../../Rule30/CopperGuardSharpEast.lean) across
the true gate.

The stationary pair supplies these checks by a fixed finite Boolean
calculation. From the traces at j and j+1 obtain the trace one site
west by XOR of the next j with the OR of the present j and j+1.
Each extra time sample reconstructs one extra western site. The
observer never edits the row.

* [General detector](../../../Rule30/CopperGuardSharpStation.lean). Require
  `0110` at the candidate on the same reconstructed row. The first
  low has exactly that prefix.
* [Later low](../../../Rule30/CopperGuardSharpSpeed.lean). Authenticate the
  visit immediately before the low. Read b+3 on the reconstructed
  row eleven ticks later. Test every possible start, without an
  external schedule.

## Two different optimality statements

**All ready inputs.** For N ≥ 20, no detector using sites i−1 and
farther east can have a smaller exact common delay. Two legal gate
positions, i−N and i−N+17, give [identical histories](../../../Rule30/CopperGuardSharpAlias.lean)
through tick N+2. The nearer gate releases at tick zero. The farther
one starts high. The first differing sample at i−1 occurs at N+3.
This bound concerns a common exact delay over all placements.

**After an initial high.** At the farthest gate a diagnostic edit
raising the actual low first changes a sample at T+N−4. This is the
earliest possible response to the edited bit itself. The [boundary
theorem](../../../Rule30/CopperGuardSharpResult.lean) proves that this last
sample makes the difference between reporting and staying quiet
at that window. The pre-edit observations are retained. A report
later on the edited copy remains possible.

The [unbounded range obstruction](../far/README.md) still applies.
The tests do not produce an indefinitely quiet Wicket or a connection
from an arbitrary running program.

## Independent checks

[Replay](copper_guard_sharp.py) uses sites 39 and 40 and N=26. It
compares the detectors to direct gate samples on another run and
checks the single-bit intervention at the farthest placement.

| Gate | First low | General | Later low |
| ---: | ---: | ---: | ---: |
| 14 | 220 | 249 | 242 |
| 27 | 44 | 73 | 66 |
| 14 | 2101 | 2130 | 2123 |

```sh
lake build Rule30.CopperGuardSharpResult
python3 -m research copper_guard_sharp
python3 -m unittest discover -s tests -p test_copper_guard_sharp.py
```
