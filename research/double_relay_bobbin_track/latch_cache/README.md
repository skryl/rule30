# A listener storing one launch date

The [interval test](../interval/README.md) works with any
infinite subsequence of genuine launch dates. It can also run online while
remembering a **single previous timestamp**. The stored date and the
interval subtraction require unbounded precision. A finite table alone
does not supply this storage.

On the first retained launch, save its timestamp. At each subsequent
launch, form the positive difference from that saved date. Remove all
powers of two, obtaining G. Decode `(−1−G) mod 2^60` as twenty octal digits
starting at the least significant end.

* A 4 means a low and a 6 means a high. Zeros are allowed only as a
  final run of padding.
* If decoding fails, keep the old date. Less than twenty commands have
  elapsed.
* Otherwise replace the saved date with the new timestamp. Report if
  the decoded word has fewer than twenty letters and contains one high.

A successful decode yields the first twenty letters of the tape at the
previously saved date, including the whole tape if shorter. The receiver
advances even when it sees a full twenty letters. This allows it to pass
over arbitrary amounts of live computation.

[Interval.decoded_prefix](../../../Rule30/DoubleRelayBobbinTrackLatchParse.lean)
proves that this parser succeeds exactly when at least twenty commands
separate the two dates. [Cache.bound](../../../Rule30/DoubleRelayBobbinTrackLatchCache.lean)
shows that after processing a retained launch, the saved timestamp belongs
to one of the last twenty **commands**. The receiver never needs the
actual command index.

For each permanently recurring halt answer, every sufficiently late
window of twenty **retained intervals** contains a report. Every report
implies halt. `Cache.windows` and `Cache.detects` include arbitrary restart
at a genuine retained launch, time translation and common power-of-two
scaling. When the first saved date is already on the terminal cycle, just
one subsequent date suffices if the two are twenty or more commands apart.
The proof allows any finite number of missing launches between successive
retained ones. It assumes exact timing and no spurious launches.

## Replay

```sh
python3 -m research double_relay_bobbin_track_latch_sparse
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_sparse.py
```

The replay retains launches with source indices
`0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049` and passes only
their dates to the listener. On the [latch example](../latch/README.md)
with `P = 010` and input `00000`, it reports at retained indices
`8, 10, 11, 12`. On input `00100` it stays quiet. Comparing just launches
221 and 2049 recovers the entire nineteen-letter tape
`0000000000000100000` on the first input.

The same script separately checks [read dates](../../../Rule30/DoubleRelayBobbinTrackLatchStrobe.lean)
with `strobe_reports`. That version compares the endpoints of each
twenty-interval window. Read dates use a different offset and their
head-dependent scaling requires a different parser. Both examples
reconstruct the external moving Queue clock from literal commands.
