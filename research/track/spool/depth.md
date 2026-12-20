# A configurable number of eight-rule passes

Choose any finite binary word and any nonnegative depth d. Build one
finite patch between two fixed period-five exteriors. On this one
ordinary Rule 30 orbit a scheduled observer sees the complete tape
and phase at initialization and after each of the first **2d + 3**
passes of the [eight-rule program](window.md). A pass consumes all
bits present at its start. Its duration in source commands depends
on the actual tape.

Two Lean results describe what survives.

* [Depth.pass](../../../Rule30/TrackSpoolDevice.lean) compares the
  observations with literal cyclic-tag commands for every input
  and depth. The physical end mark gives the useful input width.
* [Depth.causalRead](../../../Rule30/TrackSpoolRewrite.lean) changes
  only **one** generated X site on a diagnostic run. Each remaining
  complete observation agrees with the original source program on
  the corresponding changed input. The same end mark and reader
  work. All other lanes retain their values.

There is no intervention in the first result. The second is a
counterfactual test of physical influence. Neither proves that a
controller can select that edit during an ordinary run.

## Why the depth matters

Each useful bit b represents 2^d copies of the pair 0b. An active
input bit is one and a cold bit is zero. At round k put

```text
N = 2^(d + k)
M = 2^(d + 1 − k)
```

| Useful input | X letters | Y script | Next X letters while k ≤ d |
| --- | --- | --- | --- |
| 1 | N copies of 01 | N copies of Y0 Z Y0 Y1 Y0 Y1 Z | 2N copies of 01 |
| 0 | M zeros | M copies of Y0 Z | M/2 zeros |

Each 01 writes 12 bits followed by 36. A cold pair writes 12
followed by 12. Both branches return at phase 4. This makes the
contributions of all lanes composable in their original order,
independently of which bits are hot or cold. At k = d + 1 a cold
block has reached a single X0. Its Y0 Z is still correct. This is
the final promised Y row. [Source proof](../../../Rule30/TrackSpoolDepth.lean)

For example, at d = 2, useful input `101` gives measured bit lengths
192, 480, 288, 816, 528, 1560, 1032, 3084. The observer runs through
the same dates for every input, whatever its length or contents.

## What Rule 30 does

At center z the carrier is high when (z − i) mod 5 is 0, 1 or 2.
Install b at z − 2. The one position already has that value for a
live lane. A cold lane changes just that position.

1. A [leading gate](../../../Rule30/TrackSpoolFront.lean) shifts two
   sites west every six ticks. Its contacts at relative offsets −2
   and +1 hold b and its complement after those ticks. Resetting just
   −2 to either value regenerates both contacts. Material east of +2
   cannot change this result.
2. A [return clock](../../../Rule30/TrackSpoolCopies.lean) preserves
   every previous contact on its own right-moving ray while the
   leading gate supplies a fresh pair farther west. After n returns
   there are n + 1 distinct pairs on one row. Each carries the same
   original bit. The [log experiment](../../../Rule30/TrackSpoolLog.lean)
   gives independent stored values only when making diagnostic edits.
3. The [rank layout](../../../Rule30/TrackSpoolRanks.lean) assigns
   each mark its own physical site. One bank holds the active pairs,
   the other the cold letters. Every padding zero has a separate
   physical site to the east. Read the slots in input order within each bank
   as specified by the [slot projection](../../../Rule30/TrackSpoolTiles.lean).
   Omit only entirely empty sections.
4. The final possible X1 high is the leading contact. Every mark of
   the next Y lies on a fresh rank. The active Y highs that emit
   letters arrive at the four assigned child positions in order.
   The last regenerates at the new gate. All others travel on their
   existing rightward rays. Every second cold Y0 similarly reaches
   its X0 position. [Handoff](../../../Rule30/TrackSpoolHandoff.lean)
   and [feedback](../../../Rule30/TrackSpoolFeedback.lean) prove the
   individual links.
5. Lanes start far enough apart for the complete comparison, so the
   [finite-cone argument](../../../Rule30/TrackSpoolBundle.lean)
   applies to all of them at once. In the diagnostic experiment
   the overwritten X site already carries the relevant useful bit.
   Assigning the opposite value changes that one cell of the current
   tape, which can leave a malformed current slot. The claim is about
   every **later** observed configuration. All of them match the legal
   run for the alternate input. This follows from the
   [active lane and untouched neighbor proofs](../../../Rule30/TrackSpoolRedirect.lean).

## Actual observation costs

The elementary 30-tick return has a periodic right tail. A prefix
of r sites of that tail and its extension returns after at most r
period doublings. A sufficient schedule uses

```text
A(0) = 1
A(i + 1) = A(i) + 2^(40 A(i) + 3)
stamp(i) = 30 A(i)
X(k) at stamp(12 N)
Y(k) at stamp(24 N − 1)
```

The powers grow as a tower. These are mathematical bounds. Even
the smallest full-depth experiment is impractical for a literal
tick loop. The separation is ten times a radius that covers twice
the last tick and all the probes. The patch is finite, enormous,
and computed from input length and depth. Its only data-dependent
sites are the one-bit choices, one per lane.

The [delimiter](../../../Rule30/TrackSpoolDelimiter.lean) adds one
high a site east of the first unused lane center. Its right-moving
ray is high at every scheduled reading. Corresponding guard rays of
all prior lanes are low. The observer scans until its first high.
Giving it a budget of at most the useful word length returns no
answer. Any larger budget recovers the exact tape and phase. It
needs the depth, observation date, lane arithmetic and vacancy tests.
It does not need the useful bits or tape length. This end mark
selects a width and makes no claim to indicate a runtime halt.

## The next pass requires communication

[Depth.beyond](../../../Rule30/TrackSpoolParity.lean) proves exactly
what happens when the new singleton scripts are consumed. Count
the earlier cold blocks modulo two.

| Current block | Even preceding count | Odd preceding count |
| --- | --- | --- |
| Active | 2N pairs of 01 | N zero letters |
| Cold | Empty | One zero letter |

Each cold block flips the count. The final phase is 4 for even
and 0 for odd. Two independent lane lengths cannot describe this
for all words. Even allowing position-specific functions, the four
lengths for inputs 00, 01, 10 and 11 are 1, N, 4N and 8N. The sums
on opposite diagonals disagree. `noLocalLengths` checks this
obstruction. It rules out separating those output lengths. A physical
parity path or another representation remains a possible extension.

The current evolution implements many copies of one useful bit
per lane. Increasing d changes the coding and separation. The proof
does not supply an unbounded cross-lane queue, an autonomous scheduler
or a general physical halt alarm. Universality remains open.

## Reproduction

```sh
lake build Rule30.TrackSpoolParity
python3 -m research.track.spool.depth 101 2
python3 -m unittest discover -s tests/python/track -p 'test_track_spool*.py'
```

The [Python check](depth.py) is symbolic for the rank banks. It
compares them with a separate eight-rule interpreter. The six-tick
gate test separately runs actual packed Rule 30 cells. The [tests](../../../tests/python/track/test_track_spool_depth.py)
also check the post-boundary parity rule and every possible sequence
of seven gate assignments. The practical [shorter schedules](lanes.md)
have direct tick-by-tick replays.
