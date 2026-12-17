# A seven-phase stationary alarm

[Span](../latch_span/README.md) pads each X record
with sixteen zeros. This changes the test to three consecutive highs
at **phase 5 modulo 7**. The order is the order of all highs. Lows
can separate the three by any amount of time, and a high at a different
phase interrupts the match.

[Seven.actualAlarm](../../../Rule30/DoubleRelayBobbinTrackSevenAlarm.lean) proves
this equivalence on one Rule 30 receiver with any eastern continuation.
[Seven.script](../../../Rule30/DoubleRelayBobbinTrackSevenSupply.lean) gives the
conditional halting theorem for all compiled two-counter programs. It
requires delivery to the physical contacts. **There is no autonomous
link yet** from the two moving source clocks to this receiver.

## Same receiver for both clocks

One block lasts 4,194,304 ticks. Block n has phase 2n modulo seven.
The first seven phases are 0, 2, 4, 6, 1, 3, 5. The same
[western control](../../../Rule30/DoubleRelayBobbinTrackSevenWatch.lean)
works for every input. Its schedule repeats every 28 subslots and
its western exterior is ultimately periodic.

| Source | Added delay in ticks | Allowed extra delay |
|---|---:|---:|
| Prepared Queue | 0 | 29,360,128 k |
| Literal finite input | 16,777,215 | 29,360,128 k |

Use one nonnegative k throughout. The prepared reads are multiples
of the panel period, which is divisible by 2²². Literal reads are
one past a multiple of 2²². Adding 2²⁴−1 in the second case places
each read on a block boundary and preserves phase modulo seven.

## Contact and register

Each block uses four [Trio](../../track_chime/trio/README.md) subslots of
1,048,576 ticks apiece. The checkpoint begins at zero. A requested
low leaves it alone. A high advances once at phase 5 and resets at
any other phase until checkpoint 3, which is permanent.

| Checkpoint at block start | Request at phase 5 | Request at other phases |
|---|---:|---:|
| 0 | subslot 2 | none |
| 1 | subslot 1 | subslot 1 |
| 2 | subslot 0 | subslot 0 |
| 3 | none | none |

The [request proof](../../../Rule30/DoubleRelayBobbinTrackSevenFirst.lean)
holds for arbitrary bypass traffic. At tick 1,048,576 m + 12,572
in global subslot m, site 160 is low exactly on request. Read a, b,
c at sites 162, 163, 164. The sender obligation is that
`a && (b || c)` equals presence of a delayed high at the start
of the block containing m. No data are required on the fourth subslot.

## Exact first response

If the confirming high arrives at block start T, the first alarm
starts at **T + 1,063,739** and repeats every 1,048,576 ticks
forever. At site −884 either the dense rolling test or its 379
samples suffice. [Seven.first and Seven.earliest](../../../Rule30/DoubleRelayBobbinTrackSevenFirst.lean)
exclude all other starts, including those crossing a subslot boundary.

The small replay uses payload `010` and word `00000`. It computes
high dates from the source ledger and applies the physical transition
tables. Zero blocks act as the identity, so they can be skipped.

| High number from zero | Residue | Request | Next checkpoint |
|---|---:|---:|---:|
| 19 | 5 | 2 | 1 |
| 20 | 5 | 1 | 2 |
| 21 | 5 | 0 | 3 |

With word `00100` the first 600 commands reach checkpoint 2 but never
3. This pair of matching highs explains why simply dropping the third
test would be unsafe.

A separate raw Rule 30 replay starts at subslot 24 in checkpoint 2.
Only the eastern continuation changes. The rows run without edits.

| East | Observed 160–164 | Next checkpoint | Alarm at 15,163 | Alarm at 1,063,739 |
|---|---|---:|---|---|
| `001` | `01110` | 3 | no | yes |
| blank | `01010` | 2 | no | no |

The raw replay covers the final decision and the next detector. The
unbounded result uses the [prefix invariant](../../../Rule30/DoubleRelayBobbinTrackSevenMatch.lean).

```sh
lake build Rule30.DoubleRelayBobbinTrackSevenFirst
python3 -m research double_relay_bobbin_track_seven --literal
make orbit_fast preload_fast
python3 -m research double_relay_bobbin_track_seven --raw
TRACK_SEVEN_FULL=1 python3 -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_seven
```
