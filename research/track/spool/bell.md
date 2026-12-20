# A stationary alarm after interacting turns

Watch **site 0 at every tick**. Two consecutive zeros report the
presence of at least one cold input. The same run admits a purely
spatial test. Watch for `000` at sites −2, −1 and 0 in a single row.
Neither test needs to know the time, the spacing or the input length.

The [population theorem](../../../Rule30/TrackSpoolBellMany.lean) gives
two different guarantees for nonempty inputs.

* Either event is equivalent to actual source exhaustion on any word
  with **at most 4^d cold bits** at depth d. Choosing a depth with
  4^d at least the input length covers every word of that length.
* With at most four cold bits and d ≥ 1, one can also recover every
  tape and phase through pass **2d + 11** before the vertical event
  on the same run. The [scheduled tape observer](second.md) uses the
  depth, length and measured selector bits. The alarm runs independently.

[Joint theorem](../../../Rule30/TrackSpoolBellHold.lean) ·
[Spatial detector](../../../Rule30/TrackSpoolBellFixed.lean) ·
[One-bit diagnostic](../../../Rule30/TrackSpoolBellEdit.lean) ·
[Finite replay](bell.py)

## What changes in the initial row

Use a background with repeating `11100` read east to west. A live
letter is 1 and leaves the background alone. A cold letter is 0 and
clears one specified high cell. Positions and the receiver are fixed
for each depth and length. The [encoding](../../../Rule30/TrackSpoolClearCode.lean)
has standard periodic tails. Its one-cell theorem allows arbitrary
independent changes. On this family the entire nonhalting branch is
unmodified carrier. In particular the all-live row alone cannot tell
an observer how many live letters it represents.

## A phase bit reaches the clock

Let T = 30 × 2^v be a sufficiently late prefix return. In the last
twenty-site panel at T − 24, count positions from 0 at the east end.
The incoming cells supply a [five-state transfer](../../../Rule30/TrackSpoolFiveTable.lean).
Position 11 carries the parity of the number of cold bits. The
mounting places it at site −19. Read the following two samples at
the *same* site 0.

| Number of cold bits | At −19, T − 24 | At 0, T − 6 | At 0, T − 5 | Vertical result after flipping the first bit |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 1 | 00 |
| 1 | 1 | 0 | 0 | 01 |
| 2 | 0 | 0 | 0 | 01 |
| Odd, at least 3 | 1 | 0 | 0 | 01 |
| Even, at least 4 | 0 | 0 | 0 | 01 |

The first and third rows have identical parity and different results.
The other cells in the panel matter. The [transfer proof](../../../Rule30/TrackSpoolBellPanel.lean)
derives all three samples on the ordinary forward orbit. It works
back from an exact return only to determine earlier rows. No cells
are written during the run.

The comparison in the last column deliberately changes one generated
bit. The proof also permits making that change at **any earlier
qualifying return** on the same right-moving ray, including the last
tape observation. At each tick Rule 30 XORs the left input with a
function of the other two. The edit therefore travels at speed one
on its eastern boundary. Every earlier sample at the detector stays
identical. Exactly the second sample of the designated pair changes.
This does not guarantee suppression of all other alarms.

On the all-live branch the exact period-five orbit excludes both
events forever. On a cold branch the proof gives an upper bound on
the report time. Moving the finite patch west guarantees silence
through any specified number of return observations. A halting input
could first report before the pair in the table.

## Limits and a counterexample

At depth zero the same halt equivalence holds for up to **two**
cold bits and the joint observer reaches pass 7. The word
`010101111111` has three. The [literal source](../../../Rule30/TrackSpoolFiveBoundary.lean)
then enters the infinite doubling branch at turn seven, although
both alarms fire. At positive depth this very word halts. See
[Bell.failure](../../../Rule30/TrackSpoolBellRun.lean). The physical
circuit detects nonempty cold support on arbitrary words. Using
that as a halt criterion always requires a separate source proof.

The experiment gives a restricted halt reduction and a growing
number of scheduled observations. It leaves open autonomous storage
allocation, continued reuse and a halt test for a universal language.

## Companion experiment with a separator

At T − 12 one can also process completely unrestricted mixed words
through their first interacting turn. Put a constant `0001111110`
separator ahead of each letter, separated by unmodified stock. The
[transfer](../../../Rule30/TrackSpoolCrossTable.lean) carries p,
initially 1, and flips it on every cold letter. Each lane repeats
a ten-cell panel. With N = 2^(2d + 1), the records are as follows.

| Incoming p | Data b | Outgoing p | Nonempty X output | Active panel offsets |
| --- | --- | --- | --- | --- |
| 1 | 0 | 0 | None | None |
| 1 | 1 | 1 | 2N pairs of 01 | 5 and 6 |
| 0 | 0 | 1 | One zero | 0 |
| 0 | 1 | 0 | N zeros | 4 |

[Cross.runAll](../../../Rule30/TrackSpoolCrossRun.lean) includes
every earlier tape and phase on that same separated row. A previous
[fitted receiver](../../general/lamp_stop/SPOOL.md) exposed the
answer in its initial patch. The stationary tests above apply to
the plain layout. The two layouts are separate experiments.

## Reproduce

```sh
make orbit_fast
python3 -m research.track.spool.bell 10101 --literal --cross 1
python3 -m unittest tests.python.track.test_track_spool_bell
```

The replay computes the exact return panel, then evolves its last
three copies forward in the AVX runner when available. Those cells
cover the whole light cone. It checks both the unmodified and edited
trajectories. The optional separator replay checks the flag table
and compares the projected tape with a bit-by-bit tag interpreter.
It uses three repeated panels for a compact test. The full Lean
layout reserves separate sites for the emitted bits. Neither replay
runs from time zero to the astronomical return date.
