# How far can a last-moment bit veto the first Canal report?

Fix a station at site 0 with its western clock intact initially, at any
phase. Suppose its first `01` on sites 0 and 1 occurs at tick T ≥ 16.
At any tick T−n with n ≥ 10, replace **all** cells from n+1 eastward
by arbitrary bits and let the automaton run again. The first report
still occurs at T. The bound concerns the eastern edge of the past
light cone. It permits effects arriving on slower paths.

[The proof](../../../Rule30/CouplerWindowLimit.lean) uses the fact that an input
from the right cannot change a Rule 30 update whose center is high.
A difference reaching site 1 in exactly n steps from site n+1 must
therefore see all low centers over its final ten steps. The station phase
at T is forced to 11 by [synchronization](../window/README.md).
[Pulling the diagonal back](../../../Rule30/CouplerWindowRay.lean) with the
quiet western clock leaves successively 1, 1, 1, 1, 1, 1, 1, 2, 3, 4
possible words. Three further quiet predecessor steps leave 4, 16, 0.

## Nine steps are attainable

[The sharp example](../../../Rule30/CouplerWindowSharp.lean) uses the phase-11
clock to the west through site 0. Write the integer starting at site 1,
least significant bit first, with zeros beyond.

| Initial word | Later intervention | Diagonal from (30,10) to (39,1) | First report |
|---|---|---|---|
| `0x25b6` | None | `1011010011` | 39 |
| `0x25f6` | None | `0010101100` | Never |
| `0x25b6` | Set site 10 low at 30 | `0100101100` | Never |

The second row is an autonomous control differing from the first only
at site 7 initially. The third is a diagnostic edit. It isolates the
causal role of a single bit nine ticks before the report. Permanent
silence in both cases follows from entering a proven lock. The example
does not supply this bit from a running queue.

Run `python3 -m research coupler_ray` for the backward counts and finite replays
through tick 130. [Tests](../../../tests/python/coupler/test_coupler_ray.py) exercise the Python
and automatically selected runners. The all-time claims are Lean proofs.
