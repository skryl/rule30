# A generated Bobbin residue changes a later write

A single stationary Rule 30 command implements one pop of the
[Bobbin FIFO](../../forward_loom_bobbin/fifo/README.md) on ten closed states.
A generated pair returns to the same physical register. Changing
one cell in its rear slot, while the front is still occupied, switches
the next head test and the following write. The same cell can switch
the outcome in the opposite direction after arbitrarily many returns.

## The two runs

Start the original five-rule cyclic tag system
`(10000,00100,01000,0,00110)` on `00001`. Its first high command
writes `00110`. The two generated highs occupy residues 2 and 3.
Every row of the table is a physical observation at tick
`17552 n + 17132`. The source date counts ordinary binary commands,
including all skipped zeros. The write position q and each FIFO
entry are residues modulo five.

| Visit n | Source date | Binary tape | q | FIFO | Appended residues | Apex phase | Tap code |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | 00001 | 0 | 4 | 23 | 3 | 0 |
| 1 | 5 | 00110 | 0 | 23 | 1 | 11 | 12 |
| 2 | 8 | 1001000 | 0 | 31 | none | 14 | 4 |
| 3 | 9 | 0010000 | 1 | 1 | 3 | 6 | 10 |
| 4 | 12 | 000000100 | 1 | 3 | none | 7 | 14 |
| 5 | 19 | 000 | 2 | empty | none | 5 | 15 |

At visit 5 the FIFO has no more high commands. Three remaining
zeros drain and the binary tape empties at command 22. The physical
register stays at phase 5.

The four other states form a permanent cycle at q = 0. The ordinary
input `0010000100` is YY, with the two highs at positions 2 and 7.

| FIFO | Appended residue | Next FIFO | Apex phase | Tap code |
| --- | --- | --- | --- | --- |
| 22 | 1 | 21 | 1 | 13 |
| 21 | 1 | 11 | 0 | 6 |
| 11 | 2 | 12 | 4 | 8 |
| 12 | 2 | 22 | 8 | 5 |

The four taps form the integer
`x[179] + 2 x[192] + 4 x[197] + 8 x[205]`.
For every occupied state, site 179 is high exactly when the second
slot contains 2. Site 201 is independently high exactly when the
head contains 3.

## Change the rear slot before it becomes the head

On the first run, toggle only site 179 at tick 34,684, during visit 1.
The four taps now read 13 instead of 12. They still describe q = 0
and front 2, with the generated rear 3 replaced by 2. Both front
decisions append 1. On visit 2 the unedited FIFO is 31 and the
edited FIFO is 21. Site 201 now differs. The former pops 3, advances
q and leaves 1. The latter pops 2, writes another 1 and leaves 11.

Run the opposite comparison on YY at visit `4m` for any natural m.
The returning 22 becomes 23 with one toggle at the same site.
Three visits after reaching 31 the FIFO is empty. The physical
program is identical in both comparisons. A diagnostic intervention
changes one cell of the compressed register. It does not assert a
one-bit substitution between the two literal binary tag tapes.

The [landing certificates](../../../Rule30/TagRelayApexBobbinLand.lean)
use keys 80379, 523775, 234614 and 5467 followed by thirteen spins
and ten additional spins. The [two extra certificates](../../../Rule30/TagRelayApexBobbinCheck.lean)
accept the altered messages with the same western edge history.
After 420 more ticks the expected phase returns to the original
sites with the whole western continuation preserved and arbitrary
eastern data beyond the required word.
[Flip](../../../Rule30/TagRelayApexBobbinFlip.lean) proves the two physical
decisions and subsequent writes in `feedback`.

## A fixed empty detector and its scope

Read only column −884 with the standard short Apex beacon. Its
16-sample and consecutive versions agree at every start, including
windows that cross the edit. [Alarm](../../../Rule30/TagRelayApexBobbinAlarm.lean)
proves these exact schedules.

* On `00001` the first start is 89,869 and starts recur every 17,552
  ticks. Replacing the rear 3 at visit 1 suppresses every start.
* On YY there are no starts. Replacing the rear 2 at visit `4m` gives
  the first start at `17552 (4m+4) + 2109`, then one every visit.

[Source](../../../Rule30/TagRelayApexBobbinSource.lean) proves the FIFO
sampling and exhaustion equivalence for every binary tape.
[The installation](../../../Rule30/TagRelayApexBobbin.lean) and
[the four taps](../../../Rule30/TagRelayApexBobbinRead.lean) cover inputs
whose initial scan is one of the ten states above. Initial encoding
scans positions of ones and length modulo five once. A common
periodic exterior supports all ten phases. The physical queue has
at most two highs, and residue 0 never occurs as a head in this
dictionary. General Bobbin storage and unbounded FIFO capacity
remain open.

## Replay

```sh
lake build Rule30.TagRelayApexBobbinAlarm
python3 -m research tag_relay_apex_bobbin 00001 --steps 6
python3 -m research tag_relay_apex_bobbin 00001 --steps 6 --flip 1
python3 -m research tag_relay_apex_bobbin 0010000100 --steps 9 --flip 4
python3 -m unittest discover -s tests -p test_tag_relay_apex_bobbin.py
```

The replay evolves one packed Rule 30 cone. It records messages and
the detector column before comparing them with the source. It checks
the literal binary dates through the intervention, the FIFO thereafter,
all return phases and the entire remaining western word. Tests also
recompute the sixteen ordinary and two altered landing certificates.
