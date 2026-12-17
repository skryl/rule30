# A live Bobbin comparison after arbitrarily many earlier writes

For each n there are 2ⁿ labels, with two independent comparison
bits A and B. On a single Rule 30 orbit per input the source makes
**ten specific third-sweep writes per label bit** before the
deciding command. A late copy on its actual moving tap reaches a
[growing Flare terminal](../corridor_terminal/README.md).
Two consecutive zeros at **site 2** occur exactly on inputs that
eventually empty. The detector can watch continuously from tick zero.

On halting runs the terminal receives its copy **after the actual
empty launch**, at more than 2048 times the launch tick. The bit
comes from an earlier comparison. This construction does not
sense emptiness itself.

## Program and input

Use [Bobbin](../../forward_loom_bobbin/fifo/README.md) with records X = 01000
and Y = 00100. Substitute the following for each label bit in order.

| Label bit | Twenty records | Offsets of later writes |
| --- | --- | --- |
| 0 | X Y¹⁰ X⁹ | 2, 7, …, 47 |
| 1 | X⁶ Y¹⁰ X⁴ | 7, 12, …, 52 |

End with **A B A A A Y** and one binary zero. Interpret the two
letters as X on low and Y on high. The [installer](../../../Rule30/CouplerTrailBoard.lean)
takes A and B first, then the label. The underlying source tape
has 100n+31 cells.

At command 200n+61 the second sweep finishes. Each X has become
one zero and each Y has become X. Every label bit now occupies
60 symbols. Its ten high heads occur at the offsets in the table,
always in phase 3. Each appends a zero. The [individual command
proof](../../../Rule30/CouplerTrailWrites.lean) gives all 10n distinct
positions, the physical high at each and strict timing before
both the next command and the final comparison.

At **J = 260n+67**, all 10n newly written zeros are still in the
[generated queue](../../../Rule30/CouplerTrailRead.lean). The head at J is
high exactly when A and B agree. A high writes X. A low skips it.
After the rest of the printed tail and all those additional zeros
are consumed, the [entire trajectory](../../../Rule30/CouplerTrailTime.lean)
coincides with the unlabelled one with a delay of 270n commands.

| AB | Head at J | First empty command |
| --- | ---: | ---: |
| 00 | 1 | Never |
| 01 | 0 | 270n+82 |
| 10 | 0 | 270n+97 |
| 11 | 1 | Never |

## From generated cell to fixed site

For a fixed n, A and B, the 2ⁿ labels give [2ⁿ distinct physical
launch ticks](../../../Rule30/CouplerTrailLabel.lean) for J. Their actual
tapes at J agree. The lamp reads the head between that launch
and the next, strictly before the next on high. It returns every
P·2^(3J+2) ticks on the moving ray of tap 3J+1, where P = 2⁷⁴.
The supported upper Queue on and above that ray is unmodified.

Let E be the ordinary radix-eight initial age and r any nonnegative
common delay parameter. The [contact setup](../../../Rule30/CouplerTrailAlign.lean)
uses only the initial syntax and independent spacers.

    K = 2^(30n+100) + 29 + 23A + 5B + 66r
    T = P · (2^(3J+1) K − E) = 33D + 2

All equal-width labels for a given comparison deliver the same
[copy number](../../../Rule30/CouplerTrailEcho.lean), at least 2^(30n+97)+33r.
Their contact dates and fitted strips vary. The [alignment proof](../../../Rule30/CouplerTrailAfter.lean)
verifies both post-exhaustion timing and additivity of the two
comparison-bit contributions to D. The geometry encodes those bits
redundantly. It never evaluates the comparison or a future tape.

For unequal inputs the first two zeros at site 2 occur at
605D+170 and 605D+171. For equal inputs the 11-tick clock survives
forever. A [diagnostic](../../../Rule30/CouplerTrailResult.lean) flip of the
earlier sample changes the delivered bit. It may also disturb the
receiver. Flipping only the delivered cell exchanges the eventual
answers. Neither edit occurs in normal operation.

The labels change the timing and order of earlier writes. Only
the two comparison bits decide exhaustion. The family allows
arbitrarily late actual source commands and arbitrarily much
earlier work, with a scheduled contact set by input syntax.
A general unscheduled receiver for Bobbin remains open.

## Checks

```sh
lake build Rule30.CouplerTrailAfter
python3 -m unittest discover -s tests -p test_coupler_trail.py
python3 -m research coupler_trail 010101
```

Python checks the source and integer clock identities on all labels
through length four plus longer cases. The full raw orbits are
infeasibly large to replay. The terminal note gives smaller native
tests. Lean covers all label lengths, extension parameters and
infinite quiet trajectories.
