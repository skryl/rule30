# A nonhalting Rule 30 run copies the terminal neighborhood

In the [independent-probe construction](TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md)
a raw high is a correct halt signal **at a genuine meeting**. Can the
surrounding cells certify that the meeting is genuine?

For this location, any fixed neighborhood can give a false positive.
The [Lean result](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldFalse.lean) compares
ordinary Rule 30 rows from the full input encoder. It makes no changes
to either orbit.

Choose any integer radius K and positive grid period m. Take the CM2
[example program](../../../Rule30/TwoCM.lean) that terminates precisely
when the first counter is positive.

* On input (1,K) it halts. At its terminal meeting inspect every tick
  from K before the meeting to K after it. Inspect all cells through
  K places east of the pin, extending **infinitely far west**.
* On input (0,0) it runs forever. The same entire observation occurs
  arbitrarily late, including the same time and position modulo m.
  A single translation even copies these neighborhoods around every
  visit after launch.

Thus a pattern required to appear at the terminal pin cannot be a
sound signal when searched for anywhere. The argument allows an
arbitrary test on the indicated region. It includes flags at bounded
offsets and bounded delays, and finite patterns spanning several rows.
The observer can require any fixed alignment of the grid.

The result leaves open a signal that travels outside this region, a
reader with an unbounded history, or a different encoding. It also
leaves the exact two-probe theorem intact. The copy is a place where
the two probes do not jointly authorize a stop.

## Where the copy comes from

Use the time and ray pair (t,r) for site 408 + t − r. A frame f and
a delay b have reference point

```text
(370080 f + 15 b, 543348 f).
```

Let a be the initial amount of stock. At a reference point with
b ≤ 14f + a the whole half-line strictly west of that point is
a known piece of the repeating program. Its phase depends only on f.
This equality covers every cell of the half-line, including cells
that the [two-track comparison](TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_FIELD.md)
does not attempt to model.

Pick D a multiple of both the program period in frames and m, so
large that 14D ≥ a. Replace f by f + D without changing b. Even with
the other input's stock, the translated point is covered. The same
program phase gives the same half-line. The shift is 370080D ticks
later and 173268D sites west. Increasing D preserves the argument.

## Including the past and future

The initial encoded argument on (1,K) is at least K. The source
interpreter cannot halt on launch. At every later visit, including the
terminal one, f ≥ K and the remaining stock is at least 24686K.
The pin is 45410 sites west of the reference point.

Now take the earlier frame f − K and delay b + 24671K. This costs
24685K of the remaining stock and reaches the same comparison
15K ticks earlier. Its reference point is 543333K cells farther east.
The whole half-line there agrees in the two runs. The past light cone
of the last requested site at the last requested tick needs only
16K additional sites to the east. It fits. The argument works even
when K is zero.

* [Aligned stock](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldCopy.lean) and
  [distance from the front](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldDepth.lean)
* [Source inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldExamples.lean),
  [light cones](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldWindow.lean) and
  [grid phases](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldGrid.lean)
* [Quantified statement and the no-go theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldFalse.lean)

## Reduced replay

A [separate numerical check](bobbin_relay_rail_twin_gated_bundle_chain_escort_mate_copy.py)
uses two short finite loads, 4 and 2, with alternating program frames.
At ticks 370290 and 1110450 the high pins are at sites −218060 and
−564596. All 129 rows of 1025 cells around those pins agree. This
tests the physical translation. The short loads are separate from
the full interpreter proof.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldFalse
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_mate_copy
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_escort_mate_copy
```
