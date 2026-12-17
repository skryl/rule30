# Two moving Duo bits control a site-2 heartbeat

Choose **any** padded command i. A single Rule 30 orbit has a first
missed beat at site 2 iff the moving bits of commands i and i+14 are
both high. Otherwise site 2 repeats every eleven ticks forever.
The [source criterion](../../../Rule30/DoubleRelayBobbinTrackLatchDuoShutterGap.lean)
needs neither a residue test nor any intermediate bits. Positive pairs
exist beyond every cutoff iff the compiled two-counter machine halts.

**Each choice of i has its own installation.** The installer selects
the rank, computes the date and position of the second contact and
uses a strictly earlier physical reading to prepare a one-bit permit.
That earlier value is preserved on the finished orbit. The second bit
enters the gate directly from the moving source. Finding an unknown
successful rank on one finite installation remains open.

## Fourteen commands

On the [padded source](../latch_duo/README.md),
the original phase p and gap d between adjacent highs give a padded
gap

```
d + (8 if p mod 4 ≥ 2 else 0) + (16 if (p+d) mod 4 < 2 else 0).
```

Every legal padded gap is at least nine. Thus two highs fourteen
commands apart are automatically consecutive. The formula gives
fourteen precisely for p = 4 and d = 14 in the original source.
The [right-edge condition](../latch_edge/README.md)
on nonhalting runs excludes this case. The recurring terminal cycle
supplies it at offsets 20 and 34. This criterion works without the
tuning assumption on the payload length.

## Physical gate

Write u and b for the two moving bits. Let T be the actual literal
strobe date of rank i+14. Translate that source to place this strobe
at A = 1820T + 2364. The [installer](../../../Rule30/DoubleRelayBobbinTrackLatchDuoShutterPlan.lean)
keeps every initial site from A−T eastwards. This retains the literal
input and all command rays through the selected rank. On the other
side it solves the [western preimage](../../../Rule30/DoubleRelayBobbinTrackLatchDuoShutterMount.lean)
using u and the two histories at A−T+s and A−T+s+1 for 0 ≤ s < T.
No cell of the contact row is queried. This strict-past property does
not imply that the histories or the chosen geometry hide the answer.

At T the [Flare](../../flare/beam_dock/README.md) medium would have phase 114
at A. Its regular western cells extend to A−3 inclusive. The next
eight cells are `(!u) 0 b 0 0 0 0 0`. Everything further east is
free for the [gate proof](../../../Rule30/DoubleRelayBobbinTrackLatchDuoShutterGate.lean).
After two ticks sites A−2 and A−1 read the complement of u AND b
and u AND b itself.

| u | b | Rails | Western effect |
|---|---|---|---|
| 0 | either | 10 | Immediate permanent shield of age 6 |
| 1 | 0 | 10 | Permanent shield of age 8 after two ticks |
| 1 | 1 | 01 | Wave of age 0 at A−2 after two ticks |

[Shutter.first_break](../../../Rule30/DoubleRelayBobbinTrackLatchDuoShutter.lean)
classifies every possible first break, including the entire interval
before the encounter. A positive result misses a high and ends the
first vertical 00 at site 2 exactly at

```
T + 2A − 3 = 3641T + 4725 ≡ T (mod 35).
```

Flipping either the permit cell at A−2 or the payload at A at contact
suppresses the positive result. The [general classification](../../../Rule30/DoubleRelayBobbinTrackLatchDuoShutterAlarm.lean)
also covers the opposite interventions on all other input pairs.
At time zero all sites below 13 are the same period-143 pattern for
every installation. The right exterior is blank.

`Shutter.Script.inspect` and `Shutter.Script.detects` specialize this
family to the fixed eight-rule interpreter. A negative input gives
an intact heartbeat on **every** row of this family.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoShutter
make orbit_fast
python3 -m research double_relay_bobbin_track_latch_duo_shutter
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_duo_shutter.py'
```

The physical replay uses small beams. At T = 3 and A = 7824 the
earlier bit comes from site A+1 at tick 1. The source integers
237, 236, 585 and 584, low bit first starting at A−T, realize the
four input pairs 00, 01, 10 and 11. Only 584 misses a high at tick
15648. The tests check the entire column through tick 15659 and
repeat on each single-site edit. Lean establishes the infinite
negative guarantee.

The Duo source replay is separate because its literal dates are
enormous. For payload 001 and eleven zero letters the first accepted
pair starts at padded command 620. Changing the final letter to one
gives the proven live control from
[Pair](../../../Rule30/DoubleRelayBobbinTrackLatchDuoPair.lean).
