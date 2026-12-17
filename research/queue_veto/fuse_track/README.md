# From a generated Track voltage to one stationary column

The receiver reads site zero continuously from tick zero. A verified
**high** produces a first vertical `010` and restores a [FuseLine](../fuseline/README.md)
sender there. A **low** keeps the entire eleven-tick background at
zero forever. The proof uses the raw voltage ray of the compiled
eight-phase Track machine.

This is a **prepared trial**. The initializer takes a candidate command
index and its elapsed count. Identifying the right opportunity without
that preparation remains open.

## One generated comparison

For every program word P, use the actual compiled table on either
singleton input. After eight commands the input is gone. At command ten
the two tapes are entirely generated.

| Track input | Tape at command 10 | Elapsed strobes to launch | Absolute voltage strobe | First 010 at zero |
| --- | --- | ---: | --- | --- |
| 0 | `1000000000` | 2,101,755 | 2054 × 2¹⁰ | 209T + 43 |
| 1 | `0100000000` | 2,103,801 | 2056 × 2¹⁰ | Never |

T is the physical voltage tick. It is the table stride multiplied by
`(elapsed launch count + 1024)`, measured from
the installed row. The inputs use different preparations with the same
two periodic backgrounds. Silence applies to this particular warning
trial. It does not establish nontermination of the second source.

## Why the wire works

* The [plate](../../../Rule30/QueueVetoFuseTrackPlate.lean) solves for the western
  strip before starting. Every moving site from the head tap eastward
  agrees with the reference at every tick. The [clock](../../../Rule30/QueueVetoFuseTrackClock.lean)
  preserves the compiled table, the genuine tap and calibration at all
  ranks. [Encoding](../../../Rule30/QueueVetoFuseTrackCode.lean) bounds the patch.
* At a genuine launch of rank j, wait 2ʲ strobes. The raw cell at
  `s = 19 + 104T` holds the queue head. Every rank j ≥ 10 guarantees
  eleven eastern zeros by the dyadic period of the higher rays. The
  receiver has Flare phase 124 at s on its western side.
* A [high](../../../Rule30/QueueVetoFuseTrack.lean) launches the low relay at s−6
  after 17 ticks. It travels 8T+1 hops, 26 ticks each. A low engages
  a permanent shield immediately. The [wire](../../../Rule30/QueueVetoFuseTrackWire.lean)
  excludes false reports on the entire history before contact as well.
* A [diagnostic](../../../Rule30/QueueVetoFuseTrackVeto.lean) changes the high at
  (T,s) alone. The fixed column then retains its background forever.
  The ordinary runs make no interventions.

[Trial.ends](../../../Rule30/QueueVetoFuseTrackTrial.lean) identifies the two
warning ranks for the sources covered by the Track approach theorem,
conditional on a genuine ten-cell launch. [Single](../../../Rule30/QueueVetoFuseTrackSingle.lean)
discharges the authentication conditions in the example above.
[Tests](../../../tests/python/queue_veto/test_queue_veto_fuse_track.py) replay the source commands
and independently run the local receiver with different eastern tails.
The end-to-end result is a Lean proof. The full prepared rows are too
large for these finite tests.

An arbitrary supplied date may select a [spurious warning](../../../Rule30/TrackVoltageEcho.lean).
Even a genuine high on a longer tape can be ordinary. A general alarm
must authenticate both the date and the ten-cell condition on the orbit.
