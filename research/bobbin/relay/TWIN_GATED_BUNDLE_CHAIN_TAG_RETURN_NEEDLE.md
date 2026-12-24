# Two probe contacts identify the next register view

The [timed return](TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN_PORT.md) uses
the index of a first low slot and the numerical value of the output
tape. Both can be removed from the probe's stored variables.

For a fixed command bank, the external paths below require only
fixed strides, one finite phase cycle, a bounded rear read and tests
for coincident arrivals. They observe the existing Rule 30 row.
They are **external probes**, with potentially unbounded separation.
Their extra timing information comes from physical distance between
the probes. The result does not supply internal Rule 30 timing signals
or a local halt pattern.

## First contact

Let D be twice the rule count, M = 2D and G the half-slot size.
In time and east light-ray coordinates, one slot and one pulse have
displacements

```text
slot  = (30,840 G, 45,279 G)
pulse = (15, 0)
```

A point (t, r) samples site t + 408 − r at tick t. A stride is
local when the ray displacement lies between zero and twice the
time displacement. All strides below satisfy this condition.
Coincidences are tested at the prescribed endpoints.

* A first path samples the slot test. It remembers its phase modulo
  M and whether a whole period has passed. A low before that first
  complete period means immediate emptiness.
* A second path visits the possible starts of the output word.
  It starts at (15,990 G + 30, 23,483 G). Most strides advance
  one slot and 2G pulses. Every Dth stride also advances M slots
  and GM pulses.
* At the first low on the slot test, launch a follower at the
  same fixed offset as the second path. Its stride is M slots and
  GM − 1 pulses.

`Needle.contact` proves their unique meeting is at the beginning of
the selected word. From that point, move 30 ticks and 30 sites for
each sample until the first low. An empty tape is a low at the
second sample, since the first is index zero.

## The measured command

From the low ending the output word, sample 780 ticks later and
340 sites west. Continue by 14,850 ticks and 6,946 sites west.
The first high is guaranteed by index G. Its index j is the actual
rear count at the middle of the selected slot. The proof uses the
fact that the front gains nothing while the rear counts down.

If c is the new head from the bounded slot phase, the selected
append payment is (j + c)/2 − 1. This number is bounded for the
fixed bank. No computation of the tape length is required in the
probe.

## Second contact

A path from the origin and a follower launched after the rear read
meet exactly at the period number of the first selected slot. The
period number is part of the proof of uniqueness. Neither walker
stores this number. Their respective strides in slots and pulses are

```text
M(M + 1) slots and GM(M + 1) + GD + 1 pulses
M(M − 2) slots and GM(M − 2) − GD − 1 pulses
```

The offset to start the follower and a final displacement after
contact come from the bounded phase and j. The formulas are in
`Needle.ride` and `Needle.pad`. `Needle.protocol` proves the endpoint
equals the earlier timing formula on every valid admission with a
nonempty first output. `Needle.complete` proves that a return exists
and admits the next dividend. `Needle.uniquePath` proves that its
endpoint is unique.

## Verification

```sh
make orbit_fast
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_tag_return_needle
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return_needle
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleRoute
```

The small tests use analytic pulse trains to compare contacts with
the timing formulas. Separately, the native AVX-512 replay caches the
actual Rule 30 cells from the register-interface example. The path
simulator then receives only the dimensions and a cell lookup.
It detects second-step emptiness and lands at tick 2,715,315 and
ray 3,984,552, agreeing with the independently checked next entry.

The simulator uses full spacetime coordinates to schedule
coincidences. The Lean results cover the stride equations, their
light cones, sampled cells, contacts and endpoint. They do not
formalize a separate finite automaton interpreter.

## Remaining interface

Changing the observation method leaves the length issue in the
physical bank unchanged. The next dividend is present. The next
append still needs a bank valid for its new tail length.
