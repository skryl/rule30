# Two travelling probes read each Penta command

[Skate](../../../Rule30/QueueDialSkateResult.lean) replaces both instantaneous
western scans of [Gauge](../gauge/README.md) with two successive
travelling probes. Each reads **two adjacent cells per ordinary
tick** and moves west by one site per tick. No stored Rule 30 row
or instantaneous long scan is needed. The two probes finish before
the earliest possible next command.

**This is still an external reader.** A new probe starts at the
moving eastern boundary for each pass. A single observer following
one continuous trajectory cannot jump back there. The two widths,
the first observed offset and the Penta report calendar also remain
external. Total elapsed time can still encode the tape.

## What is observed

Let H be the current front width. Start the first probe after four
front laps and the second after six. Each has a budget of 2H ticks.
For a probe starting at absolute tick T, read these cells in order
on tick T+s, starting at s = 0.

| Cell | Ordinary site | Expected Flare bit |
|---|---:|---:|
| Right | T−1−s | 77+38s |
| Left | T−2−s | 76+38s |

The expected pattern repeats every 143 ticks, independently of the
program and input. Score the first mismatch as 2s for the right
cell or 2s+1 for the left. Use score 4H if neither cell ever
deviates during the pass. The head is high exactly when the
**first score is larger** than the second.

The result is available before the end of lap eight. A high ends
deletion there. A low takes two further laps. All writes and gauge
updates retain the same timing as before. No probe modifies the
orbit.

## Why a diagonal sees the initial difference

In coordinates moving east one cell per tick, a Rule 30 update at
i is the old bit at i XOR the OR of the next two bits to its east.
Thus an initial difference at i persists on its moving ray whenever
the relevant cells to its east agree.

At relative tick s the two westbound probe cells correspond to
initial coordinates −1−2s and −2−2s. Their dependence cones extend
east at most to −1 and −2. Consequently the untouched eastern input
region cannot interfere. [Ray](../../../Rule30/QueueDialSkateRay.lean)
proves that the score is the original first-mismatch offset west
from −1, capped at 4H.

## Why the budget suffices

One of the two initial mismatch positions is the rightmost change
of the tick-one row after 2H ticks. The other is the rightmost
change after 4H ticks and lies strictly farther west. Only the
nearer position needs to fall inside the probe budget.

[Speed](../../../Rule30/QueueDialSkateSpeed.lean) proves a useful bound for
any row with this periodic western half. In the first twelve ticks,
the advancing boundary of possible eastern interference stalls six
times. The six cells starting at moving coordinate −2t therefore
still have their predictable Flare phases at every t ≥ 12.
A kernel-checked table over residues modulo 143 shows that some
one of those cells differs from its initial value for every dyadic
t in range. On a live queue, 2H ≥ 16. Substituting t = 2H puts
the nearer change at or east of −4H.

Thus at least one score is strictly below the cap.
[Range](../../../Rule30/QueueDialSkateRange.lean) proves the comparison
cannot become a tie. [Veto](../../../Rule30/QueueDialSkateVeto.lean)
places every actual sample before the next release. It also proves
that a diagnostic flip at the first probe's right cell just before
or just after sampling can force opposite decisions. These flips
are separate from ordinary execution.

## Consequences and checks

The [trajectory](../../../Rule30/QueueDialSkatePath.lean) keeps the same
dates, widths and decisions for every live command. The equal-width
family of fully generated Penta words still gives opposite local
readings under shared controls. For the compiled two-counter source,
a designated high occurs exactly on termination. Every sufficiently
late report is then high, allowing arbitrary cofinal report losses.

```sh
lake build Rule30.QueueDialSkateResult
python3 -m research queue_dial_skate
python3 -m unittest discover -s tests -p test_queue_dial_skate.py
```

On the small table `1`, `0`, the generated decisions for inputs
`01` and `10` give scores (25, 26) and (26, 25). The native runner
checks each two-cell neighbourhood. The input `00` on a single
empty appendant gives scores (8, 9). Here both passes first differ
on the same relative tick, so the distinction between the adjacent
cells matters.
