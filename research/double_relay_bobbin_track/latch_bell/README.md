# A high-only seven-residue listener for the eight-rule latch

Send a pulse only when the moving Walker reads a **one**. On the
[original Queue clock](../latch/README.md), listen for
four successive intervals with residues **4, 3, 3, 4** modulo seven.
The five highs need no command numbers. On the fixed Script interpreter a
match anywhere implies halting, and after halting a match recurs every
four high pulses. Listening can begin at any high.

The [literal installation](../../track/origin/README.md) separates inputs even up to
space and time translations. On this installation, begin with the first
two highs and call their measured gap modulo seven `u`. Multiply each
gap residue by `u²` modulo seven before matching. The listener needs
neither tape length nor an absolute clock origin. Once calibrated, it
can keep that residue and restart the pattern search at any later high.

[Lean proves](../../../Rule30/DoubleRelayBobbinTrackLatchBellOrigin.lean) the
equivalence for **one fixed stationary meter** on all literal Script
inputs. The interface still needs an external moving Walker and an
external clear of one meter cell per high. There is no autonomous
wire between these two Rule 30 systems. All intervening low commands
still have to be processed by Walker. Missing high pulses are outside
the contract.

## The stationary reading

Use the [B75 meter](../../forward_loom/b75_meter/README.md). Its period is 524,288
ticks. All Walker dates in the literal installation are one tick after
an aligned return, so delay every high by 524,287 ticks. At its delivery,
change only site −3 from one to zero. Leave that site alone at all
other returns. One tick after **every aligned return**, inspect sites
−2, −1, 5 and 6. A one at −2 means silence. When −2 is zero, read
the other three bits in that order.

| Returns since last pulse mod 7 | Three bits | Elapsed ticks mod 7 |
| ---: | :---: | ---: |
| 0 | 001 | 0 |
| 1 | 011 | 2 |
| 2 | 010 | 4 |
| 3 | 100 | 6 |
| 4 | 000 | 1 |
| 5 | 101 | 3 |
| 6 | 110 | 5 |

The first pulse starts the meter. Ignore its three bits. In particular,
the listener can distinguish the seven residues and silence with four
cells in a single row. [BellMeter](../../../Rule30/DoubleRelayBobbinTrackLatchBellMeter.lean)
proves the reading for arbitrary aligned schedules, including all
intermediate quiet returns. It does not assert uniqueness at intermediate
unaligned ticks. [BellCalibrate](../../../Rule30/DoubleRelayBobbinTrackLatchBellCalibrate.lean)
checks the normalization, and [BellOrigin](../../../Rule30/DoubleRelayBobbinTrackLatchBellOrigin.lean)
connects actual Walker samples on the literal row to this meter.

## Why four intervals suffice

At phase p the appendant has octal body weight modulo seven

```
phase       0 1 2 3 4 5 6 7
weight      1 1 6 6 1 5 0 0
```

[Mass](../../../Rule30/DoubleRelayBobbinTrackLatchMass.lean) proves this table
whenever the payload length is three modulo seven, including Script's
12,885,098,495 bits. An encoded bit contributes six in either case.
The scale is 2^(192·length + 284), equal to four modulo seven.
[Gap](../../../Rule30/DoubleRelayBobbinTrackLatchBellGap.lean) gives the high-to-high
interval for d commands on the original clock as

```
4 · (1 + weight[p]) + 12 · (d − 1)   modulo seven.
```

The [two generation margins](../../../Rule30/DoubleRelayBobbinTrackLatchTiles.lean)
and [adjacency proof](../../../Rule30/DoubleRelayBobbinTrackLatchAdjacent.lean)
bound d between 6 and 14. For d = 6 the starting phase must be two
modulo four. When p modulo four is zero or one, d + (p modulo two) lies
between 8 and 11, with the additional possibility of 14 for p ≥ 4.
[The finite check](../../../Rule30/DoubleRelayBobbinTrackLatchBellDecode.lean)
shows that a match forces the first two or last two command separations
to be exactly 10, 10. Three highs with this spacing certify halting.
Conversely, the recurring cycle puts highs at offsets 0, 10, 20 and
34 in each 40 commands. Their gaps to the next high give the desired
four residues. [BellStream](../../../Rule30/DoubleRelayBobbinTrackLatchBellStream.lean)
proves soundness, arbitrary late detection and the exact eventual period.

[Every 14 consecutive queries](../../../Rule30/DoubleRelayBobbinTrackLatchBellRead.lean)
include a high. The time between queries remains unbounded. The compiled
leading zeros force the first two highs at commands 0 and 8. Their gap
is 1 modulo seven in the original clock. The literal version multiplies
every gap by the same power of two. Its observed first gap residue u
therefore satisfies u³ = 1 modulo seven. Multiplication by u² undoes
the unknown scale.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchBellOrigin
python -m research double_relay_bobbin_track_latch_bell
python -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_bell.py
```

For the small payload `010`, `00000` produces confirmations at
commands 240, 280, 320, 360 and 400. Flipping the middle bit to make
`00100` produces none in that window. Both calibrate to u = 4. These
are illustrative raw latch inputs. The full compiler theorem uses Script.

The replay computes literal high dates, advances whole meter intervals
using the proved slot law, and runs a direct Rule 30 step on each
output cone. It skips arbitrarily long silent intervals. The tests
include all seven pulse and quiet slots, all three scales, pattern
overlap, and 248 short combinations of payload and input.
