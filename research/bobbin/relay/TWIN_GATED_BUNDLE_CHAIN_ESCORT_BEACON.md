# A physical turn signal inside a coarse external window

The [Dwell](TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL.md) probe can forget
its direction as soon as the first program pulse arrives. It follows
a common path until one Rule 30 cell goes high while a coarse external
signal allows it to turn. The probe recovers the direction **after**
that high using at most five more cells.

The exact turn comes from a periodic program cell. The external signal
still needs to find the correct neighborhood on an unbounded path.
[The Dwell bound](TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL_FENCE.md)
explains why periodic data alone cannot supply that information.
This is a result about a synchronized reader.

## What the signal must do

Use Dwell's coordinates W(R,A) = (370290 R + 15 A, 543348 R).
At this point the program pin is the site 45410 cells west of
408 + tick − ray. The enable may depend on the point. Its only
requirements on the lattice are

* disable if R + A > 900 d,
* enable if R + A = 0.

It may vary arbitrarily at every other point. One implementation compares
whole time buckets, enabling when the bucket at the current tick is at
most that at tick 370275 R. For the padded 719-label interpreter, the
buckets can each be **8,561,133,000 ticks** wide. Another implementation
enables the whole strip. It is already on 570,742,200 candidates early,
and every one of those pins reads low.

After a live contact, test groups m = 1, 2, … with positions k = 1
through 18 at relative points W(S m + k, −40 m − 2 k). The first high
is in group w at k = h. Starting on the next step, follow exactly the
same W(1,−2) stride until the first enabled high. No copy of h or w
is needed. The remaining gap R + A drops by one per step.

## Why the correct turn lights up

Give each label q the new label 147 q + 21. Every reachable argument
is then 21 (7 z + 1). In the unused label positions put a live dummy
in residue class 1 modulo 7 and stops in classes 2 through 6. All real
instructions and exits still simulate the given machine.

Write T = 24000 d, P = 42 T, D = T (d + 1), C = P d, S = D + 20.
At the correct turn the frame number R satisfies

```text
R + C i = 2 D h n = P (d + 1) h (7 z + 1)
```

where i is the input and n is the new argument. Consequently R = P Q
with Q mod 7 = h mod 7. The five directions have five different
residues, all in 2 through 6. Each such position reads high. The
previous 900 d frames lie in the unused end of the delay table, beyond
every possible command pulse.

From the turn, read at successive offsets W(6 P k,0) beginning at
k = 1. The residue falls by one each time until the dummy live label
reads low.

| First low | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| Direction h | 2 | 3 | 18 | 12 | 6 |

Skip the first 2 D steps of the direction's outgoing path to allow
time for those reads. All remaining steps are as in Dwell, including
the first split and the exact halt test. The required western period
for this interpreter is 220258945633962283776000 cells. Its eastern
background is zero. Each finite input patch is effective.

## Checks

The Lean namespace `Escort.Beacon` includes `simulates`, `position`,
`coarse`, `leads`, `programmed`, `common`, `recoverKey`, `correct`,
`signal`, `outside`, `anySchedule` and `detector`. The detector equals
CM2 termination with the stated reader and external enable. No cell
is written by the reader.

The arithmetic tests include a six-step example using all five
directions. The native replay uses a compact six-frame program and a
receiver spacing of one frame. At the actual reference crossing it
reads the first high after two lows. The next three pins give 110.
The replay checks the physical pins, not the long interpreter run.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_beacon.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_beacon
```
