# Every triangular three-bit gate in one tick

Three raw bits of the [activated array](TWENTY_THREE_STRIKE.md)
make **all 128 possible triangular reversible transitions**.
Every transition appears by tick 7,992 and recurs indefinitely
at times common to every input. The same three bits act as
operands and outputs on every tick.

At time t, let X, Y and Z be the actual sites t−5, t−377
and t−749. Primes denote the same three rays one tick later,
one physical site farther east. For any choice of a bit p, a
two-entry truth table q and a four-entry truth table r, there
is a tick at which, for every installed array,

```text
X′ = X XOR p
Y′ = Y XOR q(X)
Z′ = Z XOR r(X,Y)
```

For example, p and q constantly zero with r = AND implements
Toffoli. The current operands can take all eight values even at
late ticks, by the [inverse theorem](TWENTY_THREE_STRIKE_PINS.md).
Solving for X, then Y, then Z recovers the previous triple.

The three toggles come directly from pairs of neighboring cells
under ordinary Rule 30. There is no external choice of operation.
Their order is fixed. A desired sequence of gates cannot in general
be composed by skipping the intervening ticks. The restriction
on direction also matters. Z cannot send information back to X.

## Verification in Lean

1. [Packet](../../../Rule30/BobbinRelayRailTwentyThreeStrikePacket.lean)
   and [Layout](../../../Rule30/BobbinRelayRailTwentyThreeStrikeLayout.lean)
   take 963 rays just west of the converter at k = 0. They derive
   the two alternating input cells from the converter and the
   packed iteration from the ordinary local rule. Each request bit
   is the OR of two physical sites. No trace is supplied to the proof.
2. [Choose](../../../Rule30/BobbinRelayRailTwentyThreeStrikeChoose.lean)
   uses the prefix bijection to index four sample runs by the values
   X and Y **at tick t**. Earlier cells determine each request, so
   the four runs apply to arbitrary initial Z and any remaining data.
3. [Index](../../../Rule30/BobbinRelayRailTwentyThreeStrikeIndex.lean)
   encodes the three requests by the seven truth-table bits in order
   p, q(0), q(1), r(0,0), r(0,1), r(1,0), r(1,1). For each tick it
   sets the bit with this index in a 128-bit set.
   [All](../../../Rule30/BobbinRelayRailTwentyThreeStrikeAll.lean)
   checks the union through tick 7,992 in the kernel. All 128 bits
   are set.
4. [Instruction](../../../Rule30/BobbinRelayRailTwentyThreeStrikeInstruction.lean)
   proves that every such operation occurs at t and at t + 2¹¹⁴⁴ m
   for all natural m. This common period bound follows from the
   converter. No minimality claim is made.

## Two different timings

The [independent replay](bobbin_relay_rail_twenty_three_strike_three.py)
takes all eight inputs and evolves each original light cone with
the native runner. It compares 7,994 consecutive projections per
input against a separate packed strip. It then forms two sets of
permutations.

| Map | First Toffoli | Last new operation |
|---|---:|---:|
| Current triple at t to the next at t+1 | 1,579 | 7,992 |
| Initial triple to the one at t | 964 | 1,862 |

The exact first times and the second row are finite replay results.
The recurring one-tick result is a Lean theorem. The
[tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twenty_three_strike_three.py)
also check the seven-bit code on all input words.

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_three
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_strike_three
lake build Rule30.BobbinRelayRailTwentyThreeStrikeInstruction
```

At the same time, [distant pins can show any three consecutive words](TWENTY_THREE_STRIKE_SPARSE.md)
of arbitrary finite width.
