# A halting test for the repeated-pair payloads

**Every finite Weave word at either starting phase has decidable
exhaustion when the payload consists of d copies of 01.** This covers
the growing eight-rule experiment with payload `0101` and the earlier
`01` experiment. For d positive, every infinite run eventually reaches
phase 4 with a tape of n positive pairs. After k more turns the tape
has exactly n · d^k pairs. For d zero every input halts.

[Lean decision procedure](../../../Rule30/TrackSpoolDecideRun.lean) ·
[Correctness for literal cyclic tags](../../../Rule30/TrackSpoolDecideCorrect.lean) ·
[Fast run-length version](settle.py)

The input word w means the concatenation of X records, with `0`
encoded as `10000000` and `1` as `01000000`. The initial phase can be
0 or 4. Each turn is two whole passes over the cyclic-tag queue. The
empty queue can first occur inside a turn. The test gives the turn
where its outcome is certified, without claiming the first empty pop.

## Try it

From the repository root, these examples compare every turn against
two literal passes of the eight-rule tag system.

```sh
python -m research.track.spool.settle 1011101 --check
python -m research.track.spool.settle 10011101 --check
python -m unittest tests.python.track.test_track_spool_settle
lake build Rule30.TrackSpoolDecideCorrect
```

The first example changes phase twice before it begins doubling.

| Turn | Phase | Word in X letters |
| --- | --- | --- |
| 0 | 4 | 1011101 |
| 1 | 0 | 001010 |
| 2 | 0 | 011 |
| 3 | 4 | 01 |
| 4 | 4 | 0101 |
| 5 | 4 | 01010101 |

The second example reaches the empty word after six turns. The
checker accepts a multiplicity with `-d` and a phase with `-p`.
Without `--check` it uses signed counts, including for long runs of
zeros. The Lean implementation keeps the zeros separate. The tests
compare the compressed implementation with literal CTS steps on all
5,110 choices of word through length eight, phase and d in {0,1,2,3,5}.

## Why the decision procedure always finishes

The [compiler](../../../Rule30/DoubleRelayBobbinTrack.lean) gives
a short description of a complete turn. With phase 0 keep positions
0, 2, 4 and so on. With phase 4 keep positions 1, 3, 5 and so on,
then replace each retained 1 by the payload and each retained 0 by
one zero. An odd input length switches the phase.

The [compressed sweep](../../../Rule30/TrackSpoolDecide.lean)
uses two kinds of tokens, a single zero and a positive integer n.
The integer stands for n ones in plain mode or n pairs of 01 in
paired mode. Start in plain mode. A phase-0 turn always produces
plain mode and a phase-4 turn always produces paired mode.

In paired mode a positive token is perfectly aligned or perfectly
crossed. Selecting the ones keeps a single positive token, possibly
much larger. Selecting the zeros removes the positive token, leaving
n zeros. In plain mode the selected ones remain a single token or
disappear. The key fact is that a positive token can never split
into two independently active tokens.

[Lean proves](../../../Rule30/TrackSpoolDecideRank.lean) that this
ordered list of natural numbers decreases lexicographically on every
turn before classification.

1. **Exceptional start.** One for a plain word beginning with a
   positive token, zero otherwise. A phase-4 turn always clears
   this bit. A phase-0 turn preserves a leading zero, and a paired
   word begins with a zero.
2. **Number of positive tokens.** No token makes two such tokens.
3. **Number of zero tokens.** If every positive token survives,
   no new zeros appear. On a phase-4 turn starting in paired mode,
   every token before the first zero has even width. The first
   zero must therefore be skipped. A plain word beginning with a
   zero also loses that zero on this turn.
4. **Remaining length for phase 0.** This is the expanded length
   in phase 0 and zero in phase 4. A phase-0 turn halves the length
   rounding up. A single remaining letter changes the phase to 4.

An empty tape is classified immediately. A nonempty paired tape
without zero tokens in phase 4 is the other terminal case for the
test. The [future theorem](../../../Rule30/TrackSpoolDecideCorrect.lean#L66)
gives every subsequent complete turn in closed form.

## Consequences for the search

Even an effective compiler that chose d, phase and w separately
for each program could not preserve the halting problem of a
universal two-counter machine inside these starts. Composing that
compiler with the test would decide the two-counter halting problem.
The theorem in Lean is the total decision procedure and its
equivalence with CTS exhaustion. The last implication uses the
standard undecidability of two-counter halting.

The [extra cold letter](edge.md) allows arbitrary embedded suffixes
but stays in the same decidable family. The [stationary detector](bell.md)
and [mixed-input oscillator](../../general/lamp_stop/SHUTTLE.md) remain
useful physical experiments. The mixed-input tickets become a Weave
word after one pass. This proof leaves open arbitrary unframed raw
tapes, other payloads and other Rule 30 encodings. The known
[universal eight-rule compiler](../../../Rule30/DoubleRelayBobbinTrackFixed.lean)
uses a different payload. Its external reader remains a separate issue.
