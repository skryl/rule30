# One isolated command on straight Rule 30 tracks

At input `i`, exactly one sampled cell is low over the entire infinite
six-track array for the fixed 719-label interpreter. The lane names
are stop, 1438, 2157, 4314, 8628 and 12942. The low is at index `i`
of the lane naming the instruction's multiplier or stop. All other
samples, including those arbitrarily far beyond this event, are high.
The stop lane tests **the initial instruction only**.

[Balanced switches](TWIN_GATED_BUNDLE_CHAIN_BALANCED_SWITCH.md) used
a trigger to select the date of a bank of tests. Here the reader can
watch each lane independently from tick zero forever. It needs no
trigger, first-hit convention, count of previous samples or meetings
with other probes.

## Input and exterior

Use width `G ≥ 2` satisfying `Balanced.Room`. Let `A = G+2`,
`E = 5G−1` and load the [joint](TWIN_GATED_BUNDLE_CHAIN_JOINT.md)
front and rear with `A i` and `8 G i`. Replace the first `i` frames of
the periodic table by `i` identical frames of an all-occupied filler.
Each filler frame has `181116 G` cells. Its presets come from the fixed
one-line machine `(a,b) = (0,0)`. The rear bypasses all these presets.

The *entire* finite input patch is independent of the table at fixed
width. The western exterior agrees at absolute coordinates with the
unshifted periodic table. The eastern exterior is all zero. Python
rotates the period relative to the edge of the patch to preserve its
absolute phase. `Dispatch.leftPatch`, `exterior`, `rightPatch` and
`east` prove the four parts.

## Sampling

In coordinates `(tick, ray)` the site is `tick + 408 − ray`. Start
each lane at its offset and repeat the same stride forever.

| Lane | Initial tick | Initial ray |
| --- | ---: | ---: |
| Stop | 15990 G + 15675 | 23483 G + 22931 |
| Multiplier a | 15990 G + 14865 a + 15675 | 23483 G + 21796 a + 22930 |

The stride is `(123360 G + 15 A, 181116 G)`. Each tested multiplier
satisfies `a < G`. Use `a = 0` for the stop lane's date.

At frame `k` the candidate sample addresses the physical guard at
record `8 G k + G + 1 + a`, pulse `A k + a + 2`. The filler and table
accumulate exactly the same travel time and width to this point.
Before the requested frame this pulse is strictly below the credit
`A i`. After the requested frame the earned count includes
`E (k−i) + max(opcode,a) + 1`, so the sample is again strictly
below credit. The intervening frame at `k = i` alone can have a
terminal guard. Its two guard cells implement the multiplier and
stop tests of Balanced. `Dispatch.unique` proves both directions
for every lane and date. `Dispatch.fixed` specializes all six
tracks to the fixed universal source.

## Verification and limit

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchBoard
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_dispatch.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_dispatch
```

The tests compare the lattice with record-by-record accounting.
Five finite AVX-512 checks replay all lanes of small tables across
the selected frame and its neighbors. These include two programs
with the same input patch that select different lanes. The infinite
result comes from the Lean proof.

No step here reinstalls an arbitrarily large rear on the same orbit.
A one-instruction stop test does not detect eventual machine halting.
