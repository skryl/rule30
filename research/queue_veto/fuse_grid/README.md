# Two genuine generated probes twenty commands apart

Use the compiled Track program for `00100`. Take any input of length
`L = 5 × 2^m`. Keeping every `2^m`-th letter starting at index zero
must yield either `00000` or `00100`. All other letters are free.

Both runs have a genuine high on the earlier moving probe. The fixed
receiver at zero stays on its original beat through that high. By the
second probe one branch carries another high and the other carries
a low. The high launches a returning signal. A change at just this
second high suppresses the stationary alarm forever.

| Five retained letters | Tape length and voltage at 40L−30 | Tape length and voltage at 40L−10 | Site zero | Source |
| --- | --- | --- | --- | --- |
| 00000 | 10, high | 10, high | First 010 | Halts |
| 00100 | 54, high | 42, low | Quiet forever | Never halts |

The entire original input is consumed by command 8L. The
[paired experiment](../../../Rule30/QueueVetoFuseTrackGridRetry.lean) proves
both moving values using the genuine command relation of one installed
clock per run. The [earlier tap](../../../Rule30/QueueVetoFuseTrackEarlier.lean)
is preserved throughout. On the positive branch this means the first
true warning occurred without a stationary report. The proof only
establishes the raw high there, not a second transmitting station.

## Preparation is still essential

The [constructor](../../../Rule30/QueueVetoFuseTrackGridTrial.lean) uses the
[prepared Track wire](../fuse_track/README.md). It sets the rank
`j = 40L−10` by length. For initial encoded age A and zero-based
input letter `b = w[2L/5]`, it sets the elapsed launch count to

    (2053 + 8830588026886 b) × 2^j − A.

This expression uses the very input bit that decides halting on this
restricted family. It prearranges the contact time. The two initial
words can differ in a [single letter](../../../Rule30/QueueVetoFuseTrackGridInput.lean)
while the installed patches can differ throughout. The stationary
observer does no scheduling. Selecting a contact on an arbitrary
unknown trajectory remains open.

[Thinning](../../../Rule30/QueueVetoFuseTrackGrid.lean) removes m full sweeps.
The two remaining [finite tape calculations](../../../Rule30/QueueVetoFuseTrackGridWord.lean)
are kernel checked. The [independent replay](queue_veto_fuse_grid.py)
checks the queue and dates only. The physical proof covers the full
orbit, including the complete quiet history and the diagnostic veto.
