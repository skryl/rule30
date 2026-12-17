# Three high commands signal an eventual halt

On the [eight-phase source](../overview/README.md), record just
the head bit actually consumed on each command. Count commands from
zero. **Report if the bits at j, j+10 and j+20 are all high**, for any j.
The test can run continuously with a 21-bit window. It needs no
instruction phase, no length, no checks on the intervening bits and no
assumption about bits after the queue runs out.

[Fixed.signal](../../../Rule30/DoubleRelayBobbinTrackThree.lean) proves that the
test reports exactly when the simulated two-counter machine eventually
halts. It works for the fixed universal table and for each separately
compiled program. It can report more than once. The spacing measures
**cyclic tag commands**. They have unequal physical durations on the
Rule 30 queue. A fixed Rule 30 detector remains open.

## Try two inputs differing in one letter

Use P = 00100. One raw input is X(00000), the other X(00100).
[Anchor](../../../Rule30/TrackSignalAnchor.lean) proves the second returns to
itself every two binary sweeps. Its first few highs already include a
pair ten commands apart at 32 and 42.

| Binary word | Three-high reports, indexed by the third high | First empty command |
| --- | --- | --- |
| 00000 | 170, 180, 190 | 200 |
| 00100 | never | never |

```sh
python3 -m research double_relay_bobbin_track_three 00100 00000
python3 -m research double_relay_bobbin_track_three 00100 00100
python3 -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_three
lake build Rule30.DoubleRelayBobbinTrackThree
```

The program runs a bounded replay. The nonhalting conclusion for the
second input uses the exact recurrence.

## Why a report is sound

Every nonhalting trajectory with nonempty P has at least two X records
at **every** sweep boundary. A singleton either empties at once under
the odd-position selection or survives one even-position sweep and
then empties under the odd selection. Each X record occupies eight
commands. Its intermediate output occupies at least twelve commands.
Every complete generation on a live run therefore has length at least
sixteen.

Within one generation all high positions belong to two adjacent
residues modulo four. The X records use 0 and 1. The intermediate
Y records use 2 and 3. A jump of ten changes the residue by two, so
each pair of observed highs must cross a generation boundary. There
are still at least five commands, counting the first high, before the
first boundary. Crossing the next generation takes at least sixteen
more. The sum exceeds twenty. See the [spacing lemma](../../../Rule30/DoubleRelayBobbinTrackTriple.lean)
and [soundness proof](../../../Rule30/DoubleRelayBobbinTrackTripleSound.lean).
This direction holds for arbitrary binary inputs and nonempty P.

## Why all compiled halts report

The compiler enters a [nonempty tail of zero letters](../../../Rule30/DoubleRelayBobbinTrackApproach.lean)
on every halting path. For n such letters starting in phase zero,
[the exact remaining command count](../../../Rule30/DoubleRelayBobbinTrackTimingDrain.lean)
is 40n. All paths pass through the following configurations. H is the
first empty date.

| Date | Phase | Entire raw queue | Appended by the head |
| --- | ---: | --- | --- |
| H − 30 | 2 | 1000000000 | X₀ |
| H − 20 | 4 | 10000000 | Y₀ Z |
| H − 10 | 6 | 1000000000 | empty |

These highs are three successive pops. The first **writes** the second,
which writes the third. The three never need to be present together.
[The first configuration](../../../Rule30/DoubleRelayBobbinTrackTimingThirty.lean)
and [the last two](../../../Rule30/DoubleRelayBobbinTrackTimingLast.lean) exist
on every compiled halting run. Other reports can occur earlier. No claim
of completeness is needed for arbitrary uncompiled starting words.
