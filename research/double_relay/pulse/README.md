# A four-cell clock for the moving two-counter reader

Start one site west of the rightmost one. That is the first opening.
From a current opening at C, watch the **next** position S = C − 9.
At each ordinary Rule 30 tick, including the starting tick, read

| Site | S − 14 | S − 5 | S − 4 | S − 1 |
|---|---:|---:|---:|---:|
| Opening | 0 | 0 | 1 | 0 |

On the first match move to S. The bit at S is the live gate. A
zero at S − 16 denotes the terminal key. Otherwise repeat from S.
This observer has no tape length, period or end date as an input.

[Hop](../../../Rule30/DoubleRelayPulseHop.lean) proves that the first match
is **exactly thirteen ordinary ticks** after each nonterminal opening.
[Scan and edit](../../../Rule30/DoubleRelayPulseRead.lean) give the unique
arrival date and final bit for the entire signed tape. Flipping the
live sign at tick 11 and site C − 7 still gives a first match two
ticks later. The remaining row carries the changed gate through
the same remaining tape.

## Reading the actual counter program

The [Fold header](../frame/README.md) consists of three role bits
and the live gate. Read it at the start, then after each eleven
clock events. Stop at the first judgment header. [Pulse.binary](../../../Rule30/DoubleRelayPulseFrame.lean)
proves that the resulting unique sequence gives the ordinary
two-counter instructions, including the zero exits, for X = 0
and every natural Y. Continuing the separate gate reader to the key
gives the parity of the number of ones of Y on the same row.

For Y = 9 there are twelve headers. The last is at site 15130 on
tick 1573. Eleven events later the key arrives at site 15031 on
tick 1716 with gate zero. The external observer needs a moving
position and a count modulo eleven. The Rule 30 row receives no
feedback from it. This result does not give a general interpreter.

## Why the clock never fires early

* [The three possible tags](../../../Rule30/DoubleRelayPulse.lean) immediately
  west of an opening have little-endian values 60679, 60695 or 9937.
  They agree on all four taps.
* [Recover](../../../Rule30/DoubleRelayPulseRaw.lean) uses the left-permutive
  edge of Rule 30 to deduce the preceding 39 cells from the current
  signed digit and the next tag. The proof works with an arbitrary
  outside continuation.
* [Early](../../../Rule30/DoubleRelayPulseClock.lean) exhausts the four digits,
  three next tags and two free bits. The guard is high. Every required
  cone through tick twelve lies within the resulting 42 cells.

A separate enumeration puts the 96 distinct prearrival windows
against the three possible arrival windows. Among projections onto
at most four of those same seventeen sites, only this quartet
separates the sets, even allowing arbitrary Boolean predicates.
That minimality is a Python check for the stated family of local
cones. It makes no claim for other locations or time histories.
The comparison with a local 13-tick oscillator in the queue work
motivated looking for a timing word on the moving tape.

```sh
lake build Rule30.DoubleRelayPulseFrame
python3 -m research double_relay_pulse 9
python3 -m unittest tests.python.double_relay.test_double_relay_pulse
```
