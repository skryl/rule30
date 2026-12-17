# Independent Bobbin depths reach a one-cell veto

Use the [Bobbin substitution](../../forward_loom_bobbin/depth/README.md) with
one more initial 3 on the right. The two independent depths i and j
range over all natural numbers.

    H(0) = 0                         H(3) = 333033
    A(i) = H^i(3333)                 B(j) = H^j(33333)

Encode A(i) followed by B(j) in X/Y records. Each 0 gives XXXYXX,
each 3 gives XYXXXX. Finish with XXXX and a single zero. The ordinary
Bobbin queue empties exactly when **j ≤ i**. The [split counter
race](../../compass_growth/counter_race/README.md) gives the same answer on an
ordinary Rule 30 trajectory. Watch 0011 at sites −2 through 1 on
every tick. Neither the encoder nor the detector compares the depths.

## What one generation does

Two ordinary sweeps bring the queue of absolute high positions to
A(i) B(j) with write phase zero. A simultaneous positive sweep
removes one H from each operand. The five terminal 3s of B consume
a multiple of five positions. When B finishes first, the remaining
A therefore peels to completion. If A finishes first its four 3s
shift the next write phase to four. This sends the positive B into
a nonempty word of 2s and 4s. A nonempty word without a 3 stays
nonempty without a 3 at that phase, forever.

For j ≤ i the very first empty tape is at the end of sweep i+4,
counting the two initialization sweeps and the final zero-only sweep.

## The physical relation

The input is the pair of depths in compressed form. The finite patch
is west(i) followed by east(j), meeting at the fixed site zero, with
a fixed period-143 western exterior and blank eastern exterior. Each
half depends only on its own operand. Even on valid patches, no finite
automaton reading the initial word can recognize eventual detection.
If two distinct western words reached the same state, the eastern
word for the larger depth would have to give the same verdict on both.

At tick 286n, while both blocks remain, the first deviations from the
periodic wall lie at −44−286(i−n) and 14+143(j−n). These determine the
actual compressed FIFO after 2+n source sweeps. The passive decoder
needs an unbounded search radius to do this. The alarm uses four fixed
sites. The decision uses two ordinary Rule 30 writes.

* At +26, site 1 is high exactly for n=j. It completes 0011.
* Otherwise at +53, site 3 is low exactly for n=i. A low result
  leads to permanent silence. A high result permits another peel.

On i<j, omit the left block in a second legal input. Its western
field is pure periodic material. After the same 2+i source sweeps
the two FIFOs differ by just 3333 at the front. At tick 286i+55
the **entire Rule 30 rows agree except at site 11**. The same
eastward scan from 12 finds the boundary at 143(j−i)−13. This
and the single bit at 11 reconstruct both exact successor FIFOs.

A diagnostic flip there exchanges the future rows. Lowering the veto
restores the first report after 286(j−i−1)+257 further ticks. Raising
it on the companion prevents any future report. Both the number of
earlier simultaneous peels and this remaining delay are unbounded.
The two ordinary runs use no edits.

## Scope and replay

This compares a compressed family and reconstructs its FIFO at
generation boundaries up to the decision. The eastern depth sets the
possible arrival at tick 286j+26. The western field can suppress it.
The report certifies eventual exhaustion even when a solo left drain
remains. No literal simulation of each X/Y command or general writer
that re-arms the launch is established.

| i | j | First empty source command count | First Rule 30 hit | Diagnostic release hit |
|---|---|---|---|---|
| 0 | 0 | 684 | 26 | |
| 2 | 2 | 20169 | 598 | |
| 3 | 1 | 47264 | 312 | |
| 2 | 3 | never | never | 884 |

Import [MovingReelBobbinRow](../../../Rule30/MovingReelBobbinRow.lean) and
open `Rule30.MovingReel.Peel`. The source proof is in
[Bobbin](../../../Rule30/MovingReelBobbin.lean) and
[Time](../../../Rule30/MovingReelBobbinTime.lean).
[Clock](../../../Rule30/MovingReelBobbinClock.lean) proves the physical split,
nonregularity and all detector outcomes.
[Exchange](../../../Rule30/MovingReelBobbinExchange.lean) proves the one-cell
handoff. Row proves the reconstruction bounds.

    lake build Rule30.MovingReelBobbinRow
    python -m research moving_reel_bobbin 2 3
    python -m unittest discover -s tests -p test_moving_reel_bobbin.py

The replay compares ordinary source sweeps with wall distances, checks
every detector tick through 32 ticks past the possible hit, and tests
both one-bit edits on a veto. The proofs cover all future ticks.
