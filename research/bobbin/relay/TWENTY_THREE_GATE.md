# A clock break controls a live data bit

Two independently chosen cells in the initial row determine a single
output cell on a later Rule 30 tick. That cell gives AND up to a fixed
polarity. The signal recurs on the same orbit. The delay can be
arbitrarily long, with identical periodic backgrounds for all inputs
and delays.

The physical operation uses a live data cell next to a changing command.
The result is observed on a moving ray at a date fixed by the layout.
A running program has yet to choose the switch or use this output to
halt unbounded computation.

## A run with two pins

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_gate 5
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three*.py'
```

Start with the zero-data [clock array](TWENTY_THREE_WATCH.md).
At delay setting k = 5 put the complement of selector s at site 234
and operand b at site −5. Nothing else changes.

Let xᵢ denote the bit at site t−1−i on tick t. At tick 225, the first
difference in the command x₃ appears at site 221. At tick 230, read
site 224. The replay runs each row forward from tick zero.

| s | b | x₅ x₄ x₃ at tick 225 | x₅ at tick 226 | x₅ at tick 230 |
| --- | --- | --- | --- | --- |
| 0 | 0 | 111 | 0 | 1 |
| 0 | 1 | 001 | 1 | 1 |
| 1 | 0 | 110 | 0 | 1 |
| 1 | 1 | 000 | 0 | 0 |

At tick 230 the output is NAND. The scheduled x₅ readings at
ticks 0, 46, 92, 138 and 184 are all high in this example.

## Why the command matters

The physical update on every tick is

```text
x₅(t+1) = x₅(t) XOR (x₄(t) OR x₃(t))
```

Changing only the initial operand complements x₄ at all times and
leaves x₃ unchanged. Let D(t) be the XOR of the two possible x₅
values obtained by trying the two operands with one selector. Then

```text
D(t+1) = D(t) XOR (NOT x₃(t))
```

D describes a property of the gate across inputs. One execution has
one operand and one raw output. Nothing compares two runs during an
execution. [GateControl](../../../Rule30/BobbinRelayRailTwentyThreeGateControl.lean)
proves this recurrence. [GateTrigger](../../../Rule30/BobbinRelayRailTwentyThreeGateTrigger.lean)
proves that the first difference in x₃ across selector settings changes
the sensitivity D on the very next tick. Separately, flipping only that
command cell in a diagnostic copy changes the next x₅ exactly when
the live x₄ is low.

## How the delay works

1. The intact clock ignores the operand at every multiple of 46 ticks.
   At tick 2 the raw output equals the operand. Clipping the eastern
   clock gives each ray a power-of-two period. A multiple of 46 must
   then reproduce the output at tick 2. A sufficiently long finite
   gap in the eastern clock preserves the relevant light cone.
   [Gate.copied](../../../Rule30/BobbinRelayRailTwentyThreeGate.lean)
   gives an explicit bound.
2. Every finite gap has a computable period for this observation.
   [GateFind](../../../Rule30/BobbinRelayRailTwentyThreeGateFind.lean)
   chooses the shortest gap for which some 46-tick boundary passes
   the operand. The gap one cell shorter ignores the operand on every
   boundary. The two initial rows differ at one site. With the longer
   gap in place, the first boundary that passes the operand occurs
   strictly after tick 23k.
3. [GateWire](../../../Rule30/BobbinRelayRailTwentyThreeGateWire.lean)
   fixes the initial operand polarity, selector position, output
   polarity and sample dates before the inputs are chosen. At each
   of those recurring dates x₅ equals the output polarity XOR (s AND b).
   The proofs of these statements make no edits during evolution.

The replay uses a shortcut. It tries the first high at or beyond
site 46k+3. Every shorter gap removes only zeros and leaves the
intact clock unchanged. A successful run therefore certifies the
first working length. The replay reports a finite search failure if
it never sees a response within the requested horizon.

Earlier insensitivity does not guarantee earlier highs. At k = 0 the
two selector-one outputs through tick 184 are `10001` and `10000`
on the 46-tick grid. The first three missed highs carry no operand
information. For this reason the general result supplies a recurring
scheduled gate and leaves a continuously valid halt alarm open.
