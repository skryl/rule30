# Two neighboring cells on a one-way path

A fixed finite control can detect a halt on either full eight-phase CM2 interpreter by sampling just **two adjacent Rule 30 cells every tick**. The path pauses or advances one site to the right. Its offset from the line x=t never increases and tends to minus infinity. Each ray is left behind for good.

[Duo.Small.cm2 and Duo.Small.twinCM](../../../Rule30/TrackFlagDuoSmallReader.lean) prove that for any cutoff C and any source table and initial counter state, a report after C exists if and only if the source machine terminates. The initial row is the original finite patch on zero tails. Every report has an exact winning trial by `Duo.Small.atTick`, and no external command dates or phase signals are supplied.

| Part | What it receives |
|---|---|
| [Address](../../../Rule30/TrackFlagDuoRoute.lean) | The absolute tick and fixed interpreter constants |
| Physical read | The cells at x(t) and x(t)+1 on the same unedited orbit |
| [Transition](../../../Rule30/TrackFlagDuoSmallState.lean) | A state and the two raw bits |

The finite control needs only **14 states**, including startup. The clock determines the path only. No observations, register values, program inputs or reported events affect it.

## Route

Use the [one-way Walk calendar](../walk/README.md), including its arithmetic proposal check, exponent, valid slots and dates T and F. For epoch e put m=4(e+1), r=−2−2m, F=T+m. Begin on moving ray r. Each ordinary step preserves the moving ray unless the reader pauses in absolute space, in which case it moves onto the next ray to the west.

* In an enabled epoch pause at T−3 and at every tick from F+1 through F+7.
* In a skipped epoch pause only from F+1 through F+8.

Thus every epoch consumes eight rays. [Duo.speed, Duo.range, Duo.neverReturns and Duo.leaves](../../../Rule30/TrackFlagDuoRoute.lean) prove that x(t+1)−x(t) is always 0 or 1, that

\[
-18-\lfloor\log_2(t)/2\rfloor\le x(t)-t\le -10,
\]

and that every fixed moving ray is eventually passed. [Duo.addressCorrect](../../../Rule30/TrackFlagDuoRoute.lean) proves equality with the direct arithmetic implementation. It has the same constant number of clock-word operations for a fixed interpreter, up to fixed additional arithmetic, as the [packed clock](../../../Rule30/TrackFlagWalkClock.lean).

## Detecting an opening

For a previous pair ab and current pair uv, a unit move requires some two eastern bits c,d satisfying

\[
 u=a\mathbin{\mathrm{xor}}(b\lor c),\qquad
 v=b\mathbin{\mathrm{xor}}(c\lor d).
\]

When b is one, u=a proves a pause. When b is zero, u≠a together with v=0 proves a pause. An ambiguous pair is ignored.

A detected pause issues a key three ticks later. On a winning trial the relevant western segment is all ones at T−2, by [Walk.filled](../../../Rule30/TrackFlagWalkPredecessor.lean). Six such ones force the observations at T−4 and T−3 to reveal the opening pause. [Duo.table2 and Duo.unlock](../../../Rule30/TrackFlagDuoKey.lean) recover the two previous strips by considering all sixteen assignments to their unknown eastern boundaries. No key at a winning opening can be missed.

## Detecting the end

From a key, count consecutive 00 observations, saturating at five. Report when at least five such observations are followed by 01 and then 11. The two characters in a pair are in west-to-east order. [Duo.interval](../../../Rule30/TrackFlagDuoCounter.lean) proves this description for arbitrary streams, including overlapping keys.

The last three pairs of any report are **00, 01, 11**. This sequence cannot occur on two successive unit moves. In the first pair both bits are low. Unit motion to 01 forces the next two eastern bits of the original row to be 01. The third bit at the middle time is then high, forcing the second bit at the final time low. The contradiction is [Duo.barrier](../../../Rule30/TrackFlagDuoLens.lean).

Three timing checks give the exact result.

1. A stray key from a departure pause cannot report in the same cluster, because it needs five quiet ticks first. Nor can any test stay armed until the next epoch. The [blank triangle](../../../Rule30/TrackFlagWalkTriangle.lean) would extend through the permanently high easternmost occupied cell during the long coast. This is [Duo.expires](../../../Rule30/TrackFlagDuoReport.lean).
2. A genuine opening starts observation at T on r−1 and r. Since the first possible subsequent pause is F+1, the 01 pair cannot occur before F in a reporting sequence. The m quiet pairs and the low western bit at F certify the entire blank band ending at the source. This forces the genuine halting history by [Duo.certify](../../../Rule30/TrackFlagDuoFront.lean) and [Walk.recognized](../../../Rule30/TrackFlagWalkMatch.lean).
3. For a winning trial the blank band is two cells wider on its west side. At F the high from the source arrives on r, producing 01. A pause one tick later moves the reader to r−2 and r−1, both high. Thus it reports at precisely F+1. See [Duo.arrived](../../../Rule30/TrackFlagDuoFront.lean) and [Duo.iffReport](../../../Rule30/TrackFlagDuoReport.lean).

## Fourteen states

The [general reader](../../../Rule30/TrackFlagDuoReader.lean) handles overlapping keys on arbitrary pair streams. It has at most 193 states. The smaller reader ignores any stop tags detected while checking an earlier opening. This gives a particularly short transition table.

| State codes | Action |
|---|---|
| 0 | Startup. Store the first observed pair. |
| 1 through 4 | Idle with the previous pair. On a definite stop enter state 5. Otherwise store the current pair. |
| 5 and 6 | Advance one state regardless of the pair. |
| 7 through 11 | Advance one state on 00. Otherwise return to idle with the current pair. |
| 12 | Stay on 00, enter 13 on 01, otherwise return to idle with the current pair. |
| 13 | Report if the pair is 11, then return to idle with the current pair. |

[Small.safe](../../../Rule30/TrackFlagDuoSmallState.lean) proves that the small reader can only report events recognized by the general reader. To check the converse on a physical orbit, notice that T−3 is the first possible pause in its epoch. A busy reader would require an earlier tag which survived the previous long coast despite the rightmost high bit. [Small.gone and Small.ready](../../../Rule30/TrackFlagDuoSmallReady.lean) exclude this. So every winning trial starts with the control idle. [Small.same](../../../Rule30/TrackFlagDuoSmallReader.lean) proves equality at every tick on both universal encodings.

The result is an external moving observer. The path's distance from a stationary site grows linearly, and the very large timestamps are inherited from the proposal calendar. Moving a halt signal into a fixed physical receiver remains open.

## Checks

[track_flag_duo.py](track_flag_duo.py) uses an integer from 0 through 3 for each pair. The western bit is least significant, so the physical pair 01 is encoded by 2.

```sh
python -m unittest discover -s tests -p test_track_flag_duo.py
```

The seven tests check all pairs of two-bit observations, every six-cell predecessor of the terminal three-pair word, all sixteen opening boundary assignments, the finite counter against the existential history test, the reachable product of both readers on arbitrary pair streams, the site motion, and raw and retimed physical windows. As in the three-site version, the full trial replay uses suffix periodicity to reduce the timestamp, then evolves through every ordinary tick of the window.
