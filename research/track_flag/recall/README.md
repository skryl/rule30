# How much of the path must a listener observe?

A listener with the [Solo](../slate/README.md) clock can skip long intervals of Rule 30 evolution. It can reconstruct a report at any specified ordinary tick from a predetermined list of samples. The proof works on the original finite input patch and both blank tails, for both full two-counter compilers.

Let \(L(t)=\lfloor\log_2 t\rfloor\), with \(L(0)=0\). Let r be the ordinary tick at which the listener starts. The address always uses absolute time. The bounds below concern observed bits and agreement with the uninterrupted reader. They give no deadline for the computation to terminate.

| Interface | Observations for a query at t | When all later answers agree with Solo |
|---|---|---|
| [Fresh](../fresh/README.md), no clock input to the finite reader | One cell on every tick since r | After a finite synchronization interval |
| [Recall](../../../Rule30/TrackFlagRecallResult.lean), scheduled physical windows | At most \(L(L(t))(\lfloor3L(t)/8\rfloor+11)\) bits | From \(t=r^2\) onward |
| [Recent](../../../Rule30/TrackFlagRecentResult.lean), physical marker plus public clock bits | At most \(\lfloor3L(t)/8\rfloor+10\) consecutive bits | From \(t=r+\lfloor3L(r)/8\rfloor+13\) onward |

All three use the same one-cell path. Fresh gets only the bit stream. Recall gets window boundaries from the clock and uses the physical values of the payload bits. Recent also lets the finite verifier read the public candidate bits directly from the clock. That additional input is essential to the single-window argument here.

A query requires access to the indicated samples. A running observer can save them as the orbit evolves. Retrospective queries with no archive may require recomputing earlier Rule 30 rows. The bounds are independent of the cost of generating those rows. None of the schedules controls the evolving automaton.

## Scheduled physical windows

Only the payload time of the last epoch of a candidate square can give a report. At every other tick the answer is false with no observations. The [query](../../../Rule30/TrackFlagRecallQuery.lean) determines that from t and the strobe exponent alone.

For a possible report, recover the candidate's block start and process this block from empty registers. In each epoch run the [cold marker](../../../Rule30/TrackFlagRecallWindow.lean) on T−4 through F+3 and pass the bit at F+6 to the checker if the marker succeeds. The opening begins exactly at T−4. Either every epoch delivers a bit or every epoch is silent. The first packet of a delivered block resets the comparison state, so [Recall.exact](../../../Rule30/TrackFlagRecallBlock.lean) recovers the answer with no earlier packet data.

[Recall.factors and Recall.budget](../../../Rule30/TrackFlagRecallBudget.lean) give the list and its length bound. Every sample time i satisfies

\[
    i\le t < i L(t)^{16}.
\]

[Recall.restored](../../../Rule30/TrackFlagRecallHistory.lean) therefore places every needed sample strictly after r whenever \(r^2\le t\). [Recall.listen](../../../Rule30/TrackFlagRecallListen.lean) skips any block already underway at startup. No false hit can occur while waiting. [Recall.cm2 and Recall.twinCM](../../../Rule30/TrackFlagRecallResult.lean) prove the equivalence between source termination and arbitrarily late reports for every r.

A shared [archive](../../../Rule30/TrackFlagRecallArchive.lean) of at most

\[
   (\lfloor L(t)/16\rfloor+1)(\lfloor3L(t)/8\rfloor+11)
\]

preselected one-cell samples recovers **all** answers through tick t. Different epoch windows are disjoint. The archive is a sufficient upper bound, and the proof makes no optimality claim.

## When the clock also supplies public candidate bits

Every epoch of a block has the same first-row question. [Recent.query](../../../Rule30/TrackFlagRecent.lean) reads only the final epoch's physical marker. If the row matches, the clock can regenerate each proposed bit and the finite checker can verify the same square. Candidate verification still takes up to \(L(L(t))\) bit transitions. There are no input-dependent sample times.

All physical observations now lie in

\[
   [t-\lfloor3L(t)/8\rfloor-12,\; t-3].
\]

[Recent.agrees](../../../Rule30/TrackFlagRecentResult.lean) proves that suppressing all reports for the first \(\lfloor3L(r)/8\rfloor+13\) ticks after startup suffices. The observer has every needed sample from then onward.

## Tests

```sh
lake build Rule30.TrackFlagRecentResult
python -m unittest discover -s tests -p test_track_flag_recall.py -v
```

[track_flag_recall.query](track_flag_recall.py) accepts a callback `observe(i)` returning the raw path bit at absolute tick i. The optional `recent=True` selects the clock-assisted variant. The [tests](../../../tests/python/track_flag/test_track_flag_recall.py) check disabled and active schedules, startup cutoffs, separation, sample counts, and the different behavior of the two interfaces if a payload is damaged. Active timestamps use a unit strobe to keep them representable. Matched examples use reduced windows of small tables, with the quiet bands shortened. The exact universal-time statements are proved in Lean.
