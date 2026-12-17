# A moving warning before the last Track command

A nonempty Track program word P has a fixed precursor test at every
authenticated raw cyclic-tag command. The test uses 24 taps of a moving
Rule 30 clock and the same taps on a reference snapshot. It needs no
cyclic phase input. A match gives exactly **10 or 30 commands until the
first empty tape**. For a computation compiled from the controller
using the [closing theorem](../../../Rule30/DoubleRelayBobbinTrackClosing.lean),
some match occurs if and only if that computation halts.

The taps depend on the current command number. The test assumes a
genuine launch via [Route](../../../Rule30/TrackSignalRoute.lean). It does not
authenticate launches, replace that moving observer, or produce a
stationary signal.

## The two final visits

For a binary word of n zeros and phase p equal to 0 or 1, set
M = 2n−p, truncated at zero. Each [sweep](../../../Rule30/DoubleRelayBobbinTrackTimingDrain.lean)
replaces M by its floor half M' and consumes 20n = 20(M−M') individual
cyclic-tag commands. Starting with any positive n at phase zero, the
first empty command has index 40n.

| Commands remaining | Phase in the cyclic program | Raw tape |
| ---: | ---: | --- |
| 30 | 2 | `1000000000` |
| 20 | 4 | `10000000` |
| 10 | 6 | `1000000000` |

[Thirty](../../../Rule30/DoubleRelayBobbinTrackTimingThirty.lean) and
[Last](../../../Rule30/DoubleRelayBobbinTrackTimingLast.lean) prove these exact
visits. At phase 2 the high writes X(0). At phase 6 it writes nothing.

## Recognizing the tape

Let B be the [bijective binary body](../../../Rule30/CompassQueueBinary.lean),
defined by B(empty) = 0 and B(bw) = 1+b+2B(w). The ten-bit tape has
B = 1024. The [phase-independent test](../../../Rule30/DoubleRelayBobbinTrackTimingPhase.lean)
is B mod 2^24 = 1024. It forces a ten-bit prefix, and
[the 14-bit gap test](../../track/signal/README.md) then forces the tail to be empty.
The invariant (phase + length) mod 4 = 0 leaves just phases 2 and 6.

If the phase is known modulo 4, require residue 2 and use only 20
body bits. A longer false match would require two consecutive copies
of `1000000000` at the front. In the input generation, high bits occur
only at phases 0, 1, 4 and 5. In the intermediate generation the
distance between adjacent high bits inside the remaining script is
7–9 or 11–13. A distance of 10 at the boundary leads into generated
X records. There the second high cannot have nine following low bits.
[Generation](../../../Rule30/DoubleRelayBobbinTrackTimingGeneration.lean) and
[Signature](../../../Rule30/DoubleRelayBobbinTrackTimingSignature.lean) check
every raw command, including partially processed generations.

The widths are sharp for these two residue tests on the full Track
family. Both [counterexamples](../../../Rule30/DoubleRelayBobbinTrackTimingSharp.lean)
run forever with P = `00100`.

| Input before X encoding | Command | Phase | Misleading residue | Next bit distinguishes |
| --- | ---: | ---: | --- | --- |
| `0010100000` | 190 | 6 | 1024 mod 2^19 | 525312 mod 2^20 |
| `0100100000` | 72 | 0 | 1024 mod 2^23 | 8389632 mod 2^24 |

## Moving comparison

At command j, compare the moving taps j+1 through j+k to a reference
at absolute age 2053·2^j modulo 2^(j+1+k). The [generic tap lemma](../../../Rule30/DoubleRelayBobbinTrackTimingTaps.lean)
works for any k and any body target. If the two samples disagree, their
rightmost differing tap persists under any equal delay of both snapshots.
[Probe](../../../Rule30/DoubleRelayBobbinTrackTimingProbe.lean) specializes this
to 24 taps, or 20 at phase 6.

```
lake build Rule30.DoubleRelayBobbinTrackTimingProbe Rule30.DoubleRelayBobbinTrackTimingSharp
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_timing.py
```

The independent tests replay literal source commands using the existing
Track signal code. The moving comparison and its delay law are Lean proofs.

## Tests without a body comparison

On a correctly compiled Track queue, each of the following events is
equivalent to eventual source halting. None requires guessing the date.

* The sparse FIFO contains exactly **one** pending high, at any residue.
  During each X sweep the count only rises or stays put. During each Y
  sweep it only falls or stays put. A nonhalting computation has at
  least two highs on every X boundary, hence also between boundaries.
  Conversely, the warning configuration has one high. See
  [live_count](../../../Rule30/DoubleRelayBobbinTrackSingletonBound.lean) and
  [single](../../../Rule30/DoubleRelayBobbinTrackSingleton.lean).
* Three high commands occur at j, j+10 and j+20. Other bits can be ignored.
  The [spacing proof](../../../Rule30/DoubleRelayBobbinTrackThree.lean) uses two
  forced changes of sweep type in a short interval.
* Three **consecutive pops** of the high FIFO carry phases 2, 4 and 6,
  in that order. [The gap bound](../../../Rule30/DoubleRelayBobbinTrackSuccession.lean)
  forces both gaps to be exactly ten commands.
  [Sequence246](../../../Rule30/DoubleRelayBobbinTrackResidues.lean) observes a
  changing queue. Each of the first two pops writes the next high.

The [contact proof](../../../Rule30/DoubleRelayBobbinTrackContactThree.lean)
gives the last two tests on a single Rule 30 orbit using actual low cells
at authenticated moving command openings. The sites and dates still
depend on an external reader. In particular, a singleton is a statement
about a queue, not by itself a one-cell readout.
