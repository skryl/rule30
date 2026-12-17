# A common stationary appointment for two input bits

[Anchor Station](../quiet_anchor_station/README.md) normally needs
a different capture time for every input of a given width. Here a **single**
eight-phase program has four input choices per width. All four run the same
unit-stride clock and use the same capture ray, tick and receiver program.
The first `01` at fixed sites 0 and 1 occurs at a common deadline iff
the actual cyclic tag system halts. Otherwise the detector stays quiet forever.

## A generated decision

The [scanner](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourSource.lean) starts
low. A zero toggles the state. A one preserves the state and writes `101`
when low. Its eight-phase Weave compilation is fixed. Given padding
length n, a clock calibration fixes one bit z. Choose two independent bits
a, b. The binary word before X encoding is

```text
!a a !z !b b z 0^n
```

Every word contains exactly three ones. The first tag generation consumes
8(6+n) commands and the second consumes 108+4n. Thus the first generated X
opens after **K = 156+12n** commands in every branch. Each generated `101`
writes itself again from either scanner state. No later empty tape is possible
on a surviving branch.

| a | b | Generated binary word | Raw contact | Fixed alarm |
|---|---|---|---|---|
| 0 | z | 101 | 1 | Never |
| 0 | !z | 101101 | 1 | Never |
| 1 | z | Empty | 0 | First at the deadline |
| 1 | !z | 101 | 1 | Never |

Both input bits matter. Their contributions to the initial clock age A are
independent. [Rank](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourRank.lean)
proves A = A₀₀ + 510(a + 2²⁴ b), using the little-endian X bytes.

## Finding a single appointment

Put d = 2²⁴, P = 2^(K+1) and B = 2^(K+50). Let f(i) be the adjacent-pair
reference at age B+510i on tap K+2. It complements after P indices because
510P is 255 half-periods. This only consults the fixed reference.

[Split](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourSplit.lean) proves a
general lemma. If f complements after P and 2d divides P, then somewhere
i < 2P,

```text
f(i) = f(i+d) = 1
f(i+1) != f(i+1+d)
```

Indeed, h(i) = f(i) XOR f(i+d) is P-periodic. If h were constant then
f would repeat after 2d, contradicting complementation after P. A rising
edge of h gives equal bits followed by unequal bits. Translating by P
if needed makes the equal bits high.

[Clock](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourClock.lean) takes the
first such i, z = f(i+1), and T = B + 510i − A₀₀. The resulting tick T
depends only on n. The actual contact then carries f(i+a+d b). The
[station](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourStation.lean) has
odd-tick polarity. Its entire strict west is identical on tick T for all
four inputs. The finite preparations can differ, including the western
rail that compensates for earlier raw history.

## Two separate interventions

[Generated](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourGenerated.lean)
retains the first K physical command readings and the first generated X
pulse on the installed row. That pulse occurs at U < T on the same
moving ray as the common capture. Its time U can vary by input.

* Flip just the generated pulse at U. The capture at T reverses, and so
  does every further ray sample at T + r·2^(K+3). All cells strictly
  east of those samples agree with the ordinary orbit. This test
  makes no assertion about the western rail or alarm after the early edit.
* Flip just the capture at T. The future stationary alarm reverses.
  [Resume](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorFourResume.lean) also
  follows the next two command reads, delayed by a common retry parameter
  2^50. The first stays low. The second reverses. The actual second
  appendant has length 32 on every surviving tape. The next external
  tail-counter update consequently changes by exactly 32 under the edit.
  The halted case uses the continuing zero convention of the Quiet reader.

Both tests compare counterfactual runs. The ordinary detector needs no edits.
This is a bounded appointment for each width. Neither arbitrary arrival
times nor arbitrary Weave computations have been synchronized. The
receiver's command counters remain external.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorFourResume
python3 -m research double_relay_bobbin_track_quiet_anchor_four
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_four.py'
```

The full-size theorems are in Lean. Python checks both polarities on
literal FIFO steps and verifies the time margins by integer arithmetic.
The real calibration starts at rank 158, far beyond the small replay.
A separate rank-5 Rule 30 fixture tests the clock and stationary detector
with d = 2, the same 510 stride and no FIFO. It records a pulse at
tick 73, site 5551, capture at tick 105, site 5583 and first `01` at
tick 14077 on one branch. It checks both interventions on all four inputs.
