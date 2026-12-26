# Using a computed command and an earlier count together

A [charged rewrite](CARRIER29_RIM_DUET_RUNNER.md) can transmit
its computed AND into a register driven by the same arriving count.
On one finite patch between fixed blank and period-35 exteriors,
three digits of the sum and the command occupy a single row.
The very next Rule 30 update consumes two of these digits and the
command. The sum is taken modulo eight. The old population is unbounded.

## Three digits at once

Load a word w of length L and population m, and two bits p and q.
The board contains 56 copies of w, six ordinary writes, 51 conditional
charges, two passive slots and a fixed receiver. Its western part
is identical for all words of a given length at fixed p and q.
The [board proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerThreeBoard.lean)
uses the unchanged left exterior below site −33411 and the fixed
right exterior from site 19 + 40040L onward.

At tick G = 4335 + 27328L + 1624m the raw bit at G − 5891 is
a = p AND q. At tick T = 24029 + 27328L + 1624m + 1502a, write
d, e and f for the low three bits of m+a in increasing significance.

| Tick | Site | Value |
| --- | --- | --- |
| T | T − 33411 | f |
| T | T − 33409 | e |
| T | T − 33408 | d |
| T | T − 33407 | a |
| T + 1 | T − 33408 | e XOR (d OR a) |

At tick T the three consecutive cells e, d and a feed the update at T+1. The reader
does not supply a or m. In the [accelerated replay](carrier29_rim_duet_three.py)
with w = 111 and q = 1, p = 0 gives 011 at tick 110885 and a low
next write. Setting p = 1 gives 100 at tick 112387 and a high next write.

## Why a different clock matters

If a waiting western suffix returns after every 29 quiet ticks,
the [reset constraint](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerResetLimit.lean)
makes its local trajectory through the guaranteed pulse identical
for different counts after aligning their dates. The
[589-ray converter](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerChecker.lean)
uses an internal period of 58. It takes the original 29-tick Q clock
directly, so the [restriction on the standard 58-tick rim](CARRIER29_RAIL_LOCK.md)
does not apply. On the west it emits the alternating trits 2,1.
Two zero slots first extend the available input. Relative to their
completion an arriving delay K gives its first nonalternating trit at

~~~text
453 + 58 floor(K/2) + 52 (K mod 2).
~~~

For even K the [continued output](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerLow.lean)
begins 00020. For odd K the [other output](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerHigh.lean)
begins 20002. The quotient is retained in the flight time and the
remainder appears as a raw bit. In the three-digit program K = 56m + 51a.
The receiver begins at binary 00000110 after the first 453 quiet ticks.
It returns after 64 quiet ticks. The
[finite calculation](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerThree.lean)
uses all residues, both commands and four more ticks of the active word.

A [separate selector](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerExecute.lean)
puts p and q directly at sites −2021 and −2022. The first deviation and
two successive writes occur at a single site determined by the count.
Writing A and B for the two lowest population digits, the three values are
A, NOT (p XOR A), then q XOR B if p is high and NOT (q XOR A) otherwise.
The [three-cell detector](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerDetect.lean)
requires no tick phase, but it follows a moving cut. A one-cell change
at initialization disables this version forever.

## Sending the command an unbounded distance

For digit level i ≥ 2 use 2^(i+1) copies and a fixed odd number of
charges less than 4·2^i. The [alignment calculation](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerRate.lean)
ensures that the earlier population parity D and the computed AND a
reach the same operation. Both values of a launch a moving packet,
a011, with the two possible polarities. It crosses a blank interval
to a tap j with 3+i ≤ j ≤ 4·2^i. The
[physical law](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPacket.lean)
at the end of that interval has two cases.

* For j = 5+2r the tap becomes D XOR (r mod 2) XOR a.
* For j = 6+2r its neighbor becomes b XOR (r even) XOR (a AND NOT D).
  Here b is the neighbor at contact and may depend on the earlier evolution.

The [finite construction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerStock.lean)
needs no lookahead into the count. Its size can be exponential in
the level. The digit index is chosen at installation. The optional
diagnostic flips just the packet control after contact, in a separate run.

At level two, three copies before weighting and a fixed payload of one
give a [two-bit update](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerCompute.lean).
The high sum bit, complemented old low bit and two copies of the
complemented AND meet on four consecutive sites. The next step writes
the low sum bit and restores the complement of the old high bit.

## Four digits from the arrival time

The [four-digit board](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerFourBoard.lean)
uses 88 copies of the input, padded with zeros to a multiple of seven
slots. Write N for that total number of slots. This time 21 charges
give K = 88m + 21a. The AND at G − 5891 arrives at G = 4335 + 488N + 2552m.
The [13-cell receiver](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerFour.lean)
starts with binary 1000100011001 after its first 453 quiet ticks.
Its reference returns every 128 ticks. The arrival phase in this cycle
is 120(m+a) modulo 128. Four updates later, at T = 13709 + 488N +
2552m + 632a, sites T − 18980, T − 18981, T − 18983 and T − 18986
give the low four bits of m+a, least significant first.
Here the command changes the arrival date. This result does not
require the polarity of the arriving pulse itself to change those four bits.

## Scope and replay

The coordinates depend on data. These operations give no fixed intrinsic
halt test and no unbounded loop through the same receiver. Only the
reference tap selections have arbitrary precision. No external sampling,
intervention or new initial row is used between physical operations.

~~~sh
make orbit_fast preload_fast
python -m research.general.lamp_stop.carrier29_rim_duet_checker 11 1 0
python -m research.general.lamp_stop.carrier29_rim_duet_dial 7 0 1 1
python -m research.general.lamp_stop.carrier29_rim_duet_dial 2 111 1 1 --update
python -m research.general.lamp_stop.carrier29_rim_duet_three 111 1 1
python -m research.general.lamp_stop.carrier29_rim_duet_four 11 1 1
RULE30_CHECKER_WIDE=1 python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_checker
RULE30_DIAL_WIDE=1 python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_dial tests.python.general.test_lamp_stop_carrier29_rim_duet_three tests.python.general.test_lamp_stop_carrier29_rim_duet_four
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerFourBoard
~~~
