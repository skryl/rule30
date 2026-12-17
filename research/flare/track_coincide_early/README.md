# A three-bit receiver on both halting and infinite Track runs

A fixed eight-rule [Track](../../double_relay_bobbin_track/overview/README.md) table has an
unbounded family of input tapes for which the physical Flare gate
matches **every scheduled test** until the alarm or forever. The
installer copies two input bits separately, each inverted. The
stationary oscillator at site 2 loses a high exactly when the
source eventually empties. One infinite run sends a high on the
second pin before becoming permanently silent.

This family computes NOR. All input widths use four physical patches
and the positive cases have one trigger date at a fixed receiver.
The [proof](../../../Rule30/FlareTrackCoincideEarlyFamily.lean) establishes
agreement between the actual pin traces and the cyclic tag commands.
A wire carrying the output of a moving queue on this same orbit
remains open. The examples do not establish universality.

## One installation

Use the Track table with the variable payload P equal to nineteen
ones. The initial cyclic tag tape consists of X records encoding
a binary word of length n = 9q where q is any power of two.
At indices 0, 2q, 4q, 6q and 8q use 0, a, 0, b and 0 respectively.
**Every other letter is unrestricted.** At q = 1 this gives 64
inputs, including the four representatives in this table.

| Binary word | Patch | Test digits | Source | Site 2 |
| --- | --- | --- | --- | --- |
| 000000000 | `0x3967e7` | 7 | First empty at 360 | First 00 ends at 292 |
| 000000100 | `0x3927e7` | 00002 then zeros forever | Infinite | Intact clock |
| 001000000 | `0x3867e7` | All zeros | Infinite | Intact clock |
| 001000100 | `0x3827e7` | All zeros | Infinite | Intact clock |

As in [Coincide](../track_coincide/README.md), place the patch low bit
first at s = 120 + 143m. Leave the Flare background to its west
and zeros to its east. The table uses m = 0. The installer starts
with `0x3827e7`, then sets s+16 to 1−a and s+14 to 1−b.
[All other sites](../../../Rule30/FlareTrackCoincideEarlyBoard.lean)
are fixed. There is no command replay, computed NOR, preloaded
empty date or runtime intervention in this rule.

## Read one frame every eleven ticks

Test i starts at physical tick T = 44 + 11i after four harmless
startup frames. The first command sampled is j = 40n − 30 + 144i
from the [fixed progression](../../double_relay_bobbin_track/stride/README.md).
These are separate time coordinates.

| Pin | Rule 30 cell | Requested source head |
| --- | --- | --- |
| A | Site s+6 at T | j+10 |
| B | Site s+6 at T+1 | j |
| C | Complement of site s+4 at T+3 | j+20 |

The digit is A + 2B + 4C. When A and B are both high, the new
[early pin](../../../Rule30/FlareTrackCoincideEarlyPins.lean) equals the old
third pin two ticks later. Thus a 7 initiates the same westbound wave.
Every other input leaves the gate ready. There is no test of C by a
reader in the stationary alarm. Only site 2 is monitored.

On 01 with q = 1, **command 906** is high. Site 126 at tick 89
is high too. This is the only such B sample in the entire infinite
run. The station rejects it because A and C are both low.
[An invariant set](../../../Rule30/FlareTrackCoincideEarlyHold.lean)
of 24 prefixes then forces all three pins low forever. This
permanent protection is why the installation cannot simply be
reused for a program with arbitrarily late new data.

On 00 the first test passes. The missing high ends a first pair
of zeros at tick 292 + 286m. The first empty command is 360q.
Increasing q moves the source dates and leaves the physical
alarm date unchanged.

## Why the live tests stay low

[The three live runs](../../../Rule30/DoubleRelayBobbinTrackNineteenRun.lean)
reach sweeps containing only X(1) records. At q = 1 their population
and entry command are 19 at 1472, 10 at 824 and 38 at 568, respectively.
An even-width phase-zero sweep halves the population. Its odd factor
of five or nineteen survives. An odd sweep leaves at least two records
and enters phase one. Every phase-one sweep expands at least one
selected record into nineteen ones. The tape never empties.
[All even commands](../../../Rule30/DoubleRelayBobbinTrackNineteenQuiet.lean)
now read zero. Every high occurs at an odd offset and appends a
word of even length whose highs also have odd offsets.

The [earlier samples](../../../Rule30/DoubleRelayBobbinTrackNineteenBits.lean)
are checked directly. At larger widths the discarded positions leave
the same five records after the initial halving sweeps, with a
[known shift](../../../Rule30/DoubleRelayBobbinTrackNineteenFamily.lean)
of forty commands per extra letter. The same four physical traces
therefore continue to match. The generic
[receiver theorem](../../../Rule30/FlareTrackCoincideEarlyPort.lean) for the
universal source still requires an autonomous construction supplying
all three pins on all programs.

```sh
lake build Rule30.FlareTrackCoincideEarlyFamily
make orbit_fast
python3 -m research flare_track_coincide_early 000000100 --tests 256
python3 -m unittest discover -s tests -p test_flare_track_coincide_early.py
```
