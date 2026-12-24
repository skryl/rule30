# Recover the original array from one cell per tile

On the [activated memory array](TWENTY_THREE_STRIKE.md), let
Xᵢ(t) denote the cell at t−5−372i. Its value at tick zero is the
input digit aᵢ. At **every** later tick, the first n of these
individual cells determine the first n initial digits exactly.
All 2ⁿ patterns remain possible. No extra cells, contact reports
or sample history are needed if the tick and converter offset are
known.

## Why the data survive

In the frame moving right one cell per tick, a site updates by
XOR with the OR of its two eastern neighbors. The two neighbors
of Xᵢ and everything east of them start independently of aᵢ and
all later digits. The neighboring controls can depend on the
earlier digits. Their accumulated effect is therefore

```text
Xᵢ(t) = aᵢ XOR Mᵢ(t, a₀, …, aᵢ₋₁).
```

Recover a₀ first. Having recovered digits through i−1, try a zero
at i in an independent simulation. Its output gives Mᵢ. XOR that
bit with the actual sample to recover aᵢ, then move on. This also
constructs an input for every possible output sequence.

* [Strike.exactPrefix](../../../Rule30/BobbinRelayRailTwentyThreeStrikePins.lean)
  proves that any two arrays agree on the first n primary cells
  exactly when their inputs agree to the same depth.
* [Strike.left and right](../../../Rule30/BobbinRelayRailTwentyThreeStrikeInverse.lean)
  prove the inverse in both directions. The same file shows that
  each physical toggle can be expressed as a function of the
  **current** earlier cells and time. The control at position i
  is the same in all runs with the same current prefix before i.

The inverse is an external algorithm. The physical gate uses the
two neighboring cells directly. The result leaves open how to
make the information at arbitrary depth available to a reusable
controller on the orbit itself.

## Checks

```sh
lake build Rule30.BobbinRelayRailTwentyThreeStrikeInverse
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_pins
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_strike_pins
```

The [replay](bobbin_relay_rail_twenty_three_strike_pins.py) checks
a packed strip with the proven alternating boundary against native
evolution of the original full light cone. For 11010100 at tick 3400
the eight samples read 10000111. The inverse restored 11010100.
All 3,401 snapshots agreed with AVX-512. The
[tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twenty_three_strike_pins.py)
also check every four-bit input and every prefix at three choices
of time and converter offset.

The first three operands execute [all 128 triangular gates](TWENTY_THREE_STRIKE_THREE.md)
at recurring ticks, with the same schedule for every input.
