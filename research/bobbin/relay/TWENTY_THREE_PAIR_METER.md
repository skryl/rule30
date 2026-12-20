# A physical zero flag alongside two live bits

The [four-marker register](TWENTY_THREE_PAIR.md) can travel with an
unbounded pulse count. A command reads both old bits, adds one of
−1, 0, +1 to the count, and updates the bits. **Each of the 81 possible
signed functions of two bits can be paired with either direction of
rotation.** All 162 commands fit exactly 1,854 raw cells. The zero
flag and register outputs are ordinary cells of the same orbit.

The rotating pair has fewer operations here than the standalone
register's 256 simultaneous updates. The current instruction stream
does not use the zero flag to select later instructions. That feedback
and a physical halt alarm remain open.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_meter
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_meter --pair 00 --repeat L2222 R0000 --extra 2
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_pair_meter.py'
```

Use `L` to replace `BH` with `(!H,B)`, or `R` for `(H,!B)`.
Four trailing digits select the amount to add for **old** states
`00,01,10,11` in that order. Write `0` for subtraction, `1` for hold
and `2` for addition. For example `L2002` adds one when B and H agree
and subtracts one when they differ.

The second example includes an excursion below zero. The single-cell
zero flag is guaranteed at every nonnegative balance, even after a
negative one. The full signed reading uses an external first-arrival
measurement. Its routine receives the row and number of commands
without the table sequence.

| Completed | Next | BH | Balance | First strobe tick | Site | Nominal zero flag |
|---:|---|---|---:|---:|---:|---:|
| 0 | L2002 | 00 | 0 | 77 | −41 | 1 |
| 1 | L0121 | 10 | 1 | 1301 | −671 | 0 |
| 2 | L2210 | 11 | 2 | 2525 | −1301 | 0 |
| 3 | L2011 | 01 | 1 | 3725 | −1955 | 0 |
| 4 | R0022 | 00 | 0 | 4925 | −2609 | 1 |
| 5 | R1221 | 01 | −1 | 6125 | −3263 | unknown |
| 6 | R1002 | 11 | 0 | 7349 | −3893 | 1 |
| 7 | R2101 | 10 | 1 | 8573 | −4523 | 0 |
| 8 | L2222 | 00 | 0 | 9773 | −5177 | 1 |
| 9 | R0000 | 10 | 1 | 10997 | −5807 | 0 |
| 10 | L2222 | 00 | 0 | 12197 | −6461 | 1 |

The last two instructions repeat forever on a periodic western
background. Starting at step eight, the zero flag alternates forever
in this example. The general theorem applies to arbitrary given
streams, including any eventual period.

## Physical contract

At a cut with ray index `n`, the site at time `t` is `t−n`.
A state with count `i≥0` has a prefix of `i` twelve-tick pulses
`Q=200212201220` followed by the marker for the pair. The trits
encode the influence of the two neighboring rays. All timing claims
follow the ordinary Rule 30 orbit from the initial row.

One command for signed function δ supplies a new marker preceded by
`i+101+δ(B,H)` full pulses. Waiting 101 pulses, or 1,212 ticks,
leaves `i+δ(B,H)` and the new pair at `n+1854` whenever that count
is nonnegative. The marker and count remain ready for use. This
derivation includes arbitrary prepared continuations.

The first 12 rays of every command contain the same raw word
`0xe28`, least significant bit first. At time `t` and position
`x=t−n`, write Z for the current zero predicate.

| Time | Site | Actual cell |
|---|---|---|
| t+13 | x+3 | Z AND NOT H |
| t+15 | x+4 | Z AND B |
| t+15 | x+5 | Z |

For any positive count these cells all read low. A full pulse later the
same test applies on the same rays with one less pulse. At the first
strobe the two neighboring emissions therefore recover the pair. No
monitor edits any of these cells.

## Infinite launch

Place B and H at −18 and −9 in a common 108-cell launcher, with zeros
farther east. West of the launcher put only the given instruction
stream. The 14- and 20-ray fields in the starting row use phase two,
`0x3847` and `0xe11c7` respectively. After 62 ticks the launcher
supplies the selected pair at ray 108 and the fields have become
`0x3e28` and `0xf8ba8`. The preparation uses neither a computed
balance nor the future register values. Every period of m instructions
requires a western period of 1854m sites.

For any completed step j, the strobe occupies ray `118+1854j`. Sample
every twelfth tick beginning at 77. Its first high has pulse index
`101j+balance`. This always lies between `100j` and `102j`.
The ordinary one-cell zero flag is the sample at tick `77+1212j`,
site `−41−642j`. For negative balances that sample lies after the
first high, outside the proved quiet interval.

## Lean certificates

* [Meter](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeter.lean) and [Path](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeterPath.lean)
  check nine primitive words, two abbreviations and the 162 command
  recipes against all four inputs.
* [Live](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeterLive.lean) and [Read](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeterRead.lean)
  give the unbounded transfer, re-entry and local zero sample.
* [Stream](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeterStream.lean)
  proves the launch with two independent operand sites and the exact
  periodic exterior.
* [Run](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeterRun.lean)
  and [Emit](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairMeterEmit.lean)
  give first arrival, the nonnegative nominal clock and the three
  output cells in ordinary coordinates.
