# Modular readout with one moving site per bit

On the [Escort](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md) interpreter, a
single raw bit at three places west of the rightmost one gives a
parity test. Compare its values at consecutive genuine clock turns.
They agree exactly when the new register is even. Comparing the bits
at both offsets three and four gives equality exactly for a multiple
of four.

More generally, for any fixed r, one can set up r paths of speed +1
and a table with 2^r entries. Two r-bit samples identify the new
register modulo 2^r without their dates or a reconstruction of the
space between the probes. The paths and table may depend on the
initial patch. The first two divisibility tests above use fixed
offsets and no table.

**The sampling times still carry the answer.** The clock turns are
selected by external probes at the other end of the computation.
Moving the second observation to an alternative candidate reads that
candidate correctly as well. These measurements do not distinguish
genuine visits intrinsically.

## Why every bit has a path

Use moving coordinates X(t,z) = run(x,t,z+t), where x is the installed
row. The next X(t+1,z) equals X(t,z) XOR (X(t,z+1) OR X(t,z+2)).
Let D = 45 (8229 G − 1) d. The spacing between genuine clock turns
is D n when the next register value is n.

For bit q take H = D 2^q. Compare X(0,z) with X(H,z), scanning
westward from the initial eastern edge. A difference must occur no
farther west than 408 − 181116 G (H / 15). Indeed the front in
frame H / 15 gives a high and a low at exactly this separation in
time on that moving path. If the starting comparison had found no
difference, the update would preserve the agreement there forever.

At the rightmost difference, the two eastern inputs agree. Thus this
site keeps its disagreement at every subsequent tick, with all sites
farther east still equal. It flips after H ticks and repeats after
2 H. The site for the next digit is strictly farther west.

At any phase, two r-bit packets D n ticks apart agree exactly when
2^r divides n. Induct on r, using the next flip only after all lower
digits match. Consequently the packets at t, t+D, …, t+(2^r−1)D
are all distinct and repeat in that order. Calibrate from the first
clock date t = 15 d i + 2 (D / 3) i on input i. Subtracting two
table indices modulo 2^r recovers the residue.

For the fixed 719-label interpreter, d = 4314 and G = 1191078146
give D congruent to 2 modulo 4. The five eastern bits follow a
period-eight orbit. The bit at offset three flips every two ticks
and the one at offset four flips every four ticks.

## Verification

The `Escort.Wake.Dial` theorems include `located`, `ordered`,
`installed`, `compare`, `decode`, `fixed`, `power`, `option` and
`physical`. The independent AVX-512 checks use only the eastern
32 sites on small examples. They test the table on each phase of
one cycle, without replaying the external route.

| G | d | Offsets west of edge | Last tick |
| --- | --- | --- | --- |
| 5 | 1 | 6, 7, 11 | 14,811,840 |
| 6 | 2 | 3, 4 | 17,774,280 |

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialPair
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial
```
