# A generated one waits through arbitrarily many missed visits

[Gap.experiment](../../../Rule30/HiddenTileIvyGapResult.lean) takes a cyclic
tag program with **two** instructions. Choose any n ≥ 0. The first
instruction appends 2n+2 zeros and a one. The second, marked
instruction appends either a single one or the empty word.
The inputs 0 and 1 differ only at Rule 30 site **16856**.

On input 1 the writer generates the whole word. Each successive
turn removes a zero. There are n+1 genuine visits to the marked
phase with a zero at the head. Then the generated one reaches
that phase, triggering the same detector at site **0** for all n.

* If the marked instruction appends a one, that one becomes
  the next writer. The whole sequence repeats forever.
* If it appends nothing, the tape empties. The detector reports
  exactly once.
* On input 0 the source empties before any marked visit. There
  is never a report.

## A fixed detector independent of the gap

Write P = 194945. For each possible start t at site 0 require a
zero at t + 13 and the [occupied word](../ivy_alarm/README.md)
beginning at t + P. This uses 42166 fixed samples. It needs no
clock phase, program length or external observation of the tape.

The first matching start on input 1 is P(2n+2) + 24470. In the
renewing program all later matches are separated by L = P(2n+4).
The match completes at t + P + 42164. At that time the raw child
on the marked job has already been sampled 50559 ticks earlier.

[Rise](../../../Rule30/HiddenTileIvyRise.lean) proves that a match is
exactly a change from an unoccupied to an occupied test. In
[GapMark](../../../Rule30/HiddenTileIvyGapMark.lean) this is equivalent to
the source predicate `Plan.Target.marked` on the later turn.
[Loaded.reports and Loaded.target](../../../Rule30/HiddenTileIvyGapReport.lean)
give the correspondence with `CTS.next` at all times. The positive
writer at the start of each later cycle follows an occupied job
and therefore cannot cause another report.

## The actual dependency

[Loaded.miss, Loaded.response and Loaded.dependence](../../../Rule30/HiddenTileIvyGapResult.lean)
cover every live cycle, including the entire pending word at
each unsuccessful visit. Each head is tested by a real 232-cell
singleton aperture. For an occupied turn k the writer is at
site 1640 on tick Pk + 15977 and the generated child at site
1733 on tick Pk + 16075. [Loaded.action](../../../Rule30/HiddenTileIvyGapReport.lean)
uses the latter sample to decide whether the appendant is written.

Flip either of those cells in a separate replay. This works on
the initiating turn or on the final marked turn of **any** cycle.
Every earlier marked report survives, and all reports from the
affected cycle onward disappear. [Loaded.discard](../../../Rule30/HiddenTileIvyGapVeto.lean)
proves that every future decoded tape is empty. The ordinary runs
have no edits or forced boundary.

## A clock for exhaustion

Compare each site-0 sample with the sample L ticks earlier.
[GapClock](../../../Rule30/HiddenTileIvyGapClock.lean) proves that a mismatch
occurs exactly when the source empties. The renewing input 1 keeps
the clock forever while still reporting marked launches. Input 1
with a terminal mark first breaks it at L + 24483. Input 0 first
breaks it at L + 24616 in either program.

The pending tape has the special form of a string of zeros followed
by one. Its length is encoded by the position in a recurring sequence
of 2n+4 control maps. The two physical bits tell whether that pending
word is present. The initial row supplies the spacing, and live
feedback determines whether another cycle occurs. This is a
compressed queue for this family. It does not carry arbitrary strings.
