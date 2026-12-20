# Two complete Track commands in a single Rule 30 run

[Whole commands](../../../Rule30/TrackSpoolDuoRun.lean) ·
[Fixed eight-appendant program](../../../Rule30/TrackSpoolDuoFixed.lean) ·
[Counter results](../../../Rule30/TrackSpoolDuoCounter.lean) ·
[Intervention](../../../Rule30/TrackSpoolDuoStrikeCounter.lean) ·
[Independent alarm](../../../Rule30/TrackSpoolDuoJoint.lean) ·
[Replay](duo.py)

A Track command can take many cyclic-tag sweeps. Duo displays the
initial binary word and the **complete binary outputs of two commands**
on a single ordinary Rule 30 orbit. This includes the frames, shadows,
guards, junk and last marker. The comparison is at the exact number
of individual cyclic-tag pops for each endpoint. The fixed program
specialization covers every input of the universal counter interpreter.

For a live counter instruction, the first command grows the array and
the second checks the selected counter. A raw cell reports whether that
counter is zero. A taken zero branch already yields the full successor
state. On the other path the tape contains the pending address scan.
That scan still needs three controller commands per digit.

The observer remains external. It reads physical control pins, selects
fixed masks and drops vacant slots. The observations cover a bounded
number of commands. There is no proof that the same board continues
computing arbitrary later commands.

## What the two bits carry

A framed word has one real cell for each controller letter. The lead
cell carries a special flag. Extra symbols for padding, shadows and the
end of the word never toggle the carry. A real cell toggles the bit by
its flag, except that in halt mode only the lead toggles.

| Command | Information used for each physical slot |
| --- | --- |
| Local | The symbol alone |
| Prefix | Parity of the flags strictly before this symbol |
| Broadcast | Whether a flagged cell exists, and whether it has already passed |
| Halt | Whether the lead has already passed |

A valid broadcast has at most one flagged real cell. Its terminal
parity therefore gives the result of the broadcast. A valid prefix
has even parity. The distinction between the two sides of a broadcast
matters for the exact lengths of padding around each payload.

Each original symbol gets a fixed gate. Write the two carry bits
as a and d. The update is

```text
a' = a XOR event(symbol)
d' = d XOR eventParity(first expansion of this symbol, incoming a, g)
```

Here g is a hypothesis for the first terminal bit. Both possible
values get a strip. All eight maps of this form are implemented by
[76 physical sites](../../../Rule30/TrackSpoolDuoWire.lean).
The second carry accumulates the flags of the first output in order,
including any additional real cells emitted by a symbol. The identity
is proved in [Duo.high](../../../Rule30/TrackSpoolDuoAction.lean).

## Where the data lives

Read the patch from east to west. Both exteriors of the standalone
board have period five. One panel contains 304 sites. A segment
consists of r neutral panels, where r is one more than the largest
required mask length in the [finite tables](../../../Rule30/TrackSpoolDuoBounds.lean).
A symbol occupies B/2 segments plus its gate. Exactly one segment
names that symbol. B is the binary Track compiler's scale.

```text
east       8-site lead
           n independent symbol slots with g = 0
           41-site terminal and 12-site reset
           n independent symbol slots with g = 1
west       41-site terminal

slot       segments 0 .. B/2 - 1             gate
segment    header panel, then one panel per bit, then spare panels
```

Set L = 304 r (B/2) + 76 and W = 8 + nL + 53 + nL + 41.
The date T(i) is 30 times 2 raised to W+i. Sampling a ray j sites
west of the initial anchor z at date t means reading site z−j+t.
The comparison costs below are defined by
[Track.Timing.commands](../../../Rule30/DoubleRelayBobbinTrackTiming.lean).
They never schedule the Rule 30 observations.

| Physical time | Raw word | Cyclic-tag pops |
| --- | --- | --- |
| T(0)−6 | Initial tape U | 0 |
| T(1)−5 | First complete result V | cost(U) |
| T(2)−6 | Second complete result | cost(U) + cost(V) |

At the first output the terminal of the first strip, offset 6,
selects the appropriate strip. For candidate incoming low bit b,
a panel reports an active high at 76b+33 and a low at 76b+7.
At the second output the original low terminal bit is available
again at offset 40. The selected strip's high bit is read at offset
12. For candidate q = a + 2d use panel pair number (−q) mod 4,
high at offset 35 within the pair and low at offset 18. Header
panels select occupied slots. The two control bits for the command
kind use the first symbol. Every mask is indexed by a symbol and
finite controls. The reader never scans a prefix to recompute its
parity. See [Duo.reused](../../../Rule30/TrackSpoolDuoProgram.lean).

[Duo.commands](../../../Rule30/TrackSpoolDuoRun.lean) requires a
packed input beginning with a non-junk symbol, uniform valid command
modes, a live first command, a valid successor, and nonempty outputs
of live letters. The second command may halt. The same assumptions
hold at all finite live counter starts, with the normal encoding
[Track.Binary.word](../../../Rule30/DoubleRelayBobbinTrackTwo.lean).

## Single-cell diagnostic

Every displayed high of V has a particular physical cell at T(1)−5.
[Strike.causal](../../../Rule30/TrackSpoolDuoStrikeRun.lean)
flips just that cell and continues ordinary Rule 30 to T(2)−6.
The selected strip remains the same. The second terminal bit used
by the observer inverts, including when the changed cell is many
symbols away.

[Machine.causal](../../../Rule30/TrackSpoolDuoStrikeCounter.lean)
chooses the unique high among the first B/2 eligible positions of V.
It survives the next selection and names the next leading control
letter. Removing that high inverts the selected-register zero test.
This establishes causal sensitivity. The edited word may violate
the source format. The proof makes no claim that changing one cell
executes a valid alternative program.

## Physical alarm on the same row

[Joint.both](../../../Rule30/TrackSpoolDuoJoint.lean) installs a
[Bank register](../../../Rule30/LampStopBankSource.lean) to the
west of Duo. The two devices receive independent copies of the input.
The combined exteriors have periods two and five with fixed phases.
A stationary 193-site detector fires exactly once at the stated Bank
date if the initial controller state, its successor, or its second
successor has halt mode. Otherwise it stays silent forever. The
eastern display and its diagnostic are preserved. The eastern
output does **not** drive this western alarm.

For live counter starts, [Joint.together](../../../Rule30/TrackSpoolDuoJointCounter.lean)
specializes the event to a taken zero branch directly into halt.
A nonzero decrement whose destination halts needs additional
commands before that destination becomes visible.

The example tests X. Zero goes to halt. Nonzero decrements X and
then increments it forever. [Joint.separates](../../../Rule30/TrackSpoolDuoJointCounter.lean)
proves full halt equivalence for this decidable family. Holding Y
fixed and restricting X ≤ Y fixes both the display geometry and
the detector date.

## Reproduce the two-command comparison

```sh
python -m research.track.spool.duo --x 0 --y 1
python -m research.track.spool.duo --x 1 --y 1
python -m research.track.spool.duo --pc 1 --x 1 --y 0
python -m unittest discover -s tests/python/track -p test_track_spool_duo.py
```

| Input to the example | Initial raw bits | First raw bits | Zero pin | After cut |
| --- | ---: | ---: | ---: | ---: |
| X = 0, Y = 1 | 161,062,862,848 | 73,889,011,053,133,824 | 1 | 0 |
| X = 1, Y = 1 | 161,062,862,848 | 74,768,626,797,789,184 | 0 | 1 |

The replay uses the six exact Rule 30 inverse transfers near a
prefix return. It checks every distinct neutral panel before
skipping repeated copies and keeps the repetition count symbolic.
Binary tapes are compared as complete alternating runs of zeros
and copies of the same P against the independent Track selector.
The intervention reapplies the final layer to an actual edited
panel. The tests also scan every site on shorter panels and check
both branches. The replay does not step forward to astronomical
dates or run the separate western detector.
