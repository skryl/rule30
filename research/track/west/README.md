# A westward contact on every two-tick window

[Local link](../../../Rule30/TrackWestContact.lean) · [Eastern interval](../../../Rule30/TrackWestClear.lean) · [Compiled inputs](../../../Rule30/TrackWestCounter.lean)

The [early warning](../voltage/README.md) sends a one-step signal west
on each of three fixed eight-rule interpreters. At each high the
contact repeats during an interval whose length grows with the
command rank. All low trials in the corresponding interval are
silent. Every echo works, with no last echo.

**This remains command-clocked.** It needs the moving reader's
launch, edge measurement and ray. The source of each next
opportunity moves east by one cell per tick. The result does not
deliver these repeated contacts to one stationary receiver.

## One ordinary tick

For a proposed source at i, look at its two western neighbors.
Require site i − 1 to be low. Call it a receipt when its new
value differs from the old value at i − 2. Only western sites
are observed in this test. With this low ready bit, Rule 30 writes
the old value at i − 2 XOR the sending cell. Thus only a high
can pass. Clearing the sender alone at this instant suppresses
the receipt in a separate diagnostic run.

If the two eastern cells are zero, the source value moves one
site east unchanged. The western neighbor in that new frame is
the old neighbor XOR the source. Thus a high gives exactly one
receipt out of two consecutive opportunities, whether or not
the first was ready. A low gives neither. No assumption about
the western continuation is required.

## Repeated opportunities

At raw command j, wait this number of strobes for any k ≥ 0

    2^j + k·2^(j+2).

The ray for rank j+1 holds the same raw voltage at every one of
these times. The region strictly to its east agrees with the
initial clock. In particular the next j+1 cells are blank by
strict decrease of the tap coordinates. These zeros guarantee
that the receiver can begin at any ordinary tick offset t with
2t < j. The two-opportunity test then transmits the head bit.
The span test still excludes empty and other lengths.

The observer can identify a pair for each warning rank, thirty
and ten commands before the first empty. At echo k > 0 a receipt
can be later in physical time than other command launches. The
echo test does not advance the reader. Its comparisons use the
same unedited orbit.

## Checks

```sh
lake build Rule30.TrackWestCounter
python3 -m research track_west
python3 -m unittest discover -s tests -p test_track_west.py
```

The short-header windows test 756 pairs including both high and
low data. A separate replay checks the single-site veto on every
four-cell western context. The universal header bounds make full
interpreter replays impractical.
