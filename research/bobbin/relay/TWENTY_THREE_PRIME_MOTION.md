# A generated zero decision drives signed arithmetic

The [count test](TWENTY_THREE_PRIME_FLAG.md) now supplies the live
control of a programmable [Flow](TWENTY_THREE_LOGIC_FLOW.md) arithmetic
stream. Each instruction has one independent literal and two tables.
An entry selects a change of −1, 0 or +1 and a new control. The table
index is the pair (old control, literal), in order 00, 01, 10, 11.
All 81 charge tables and 16 control tables use the same width.

A program can be empty. The periodic background then takes the
decision directly and keeps it forever. If the score was positive the
new count grows by one at each instruction. If it was zero the new
count stays zero. The natural computation uses one unmodified orbit.
There is no new data source, reset or intervention after initialization.

The source score is **consumed** by the first test. The growing count
is a fresh register. Its scheduled zero report does not branch the next
instruction. The periodic controller eventually holds one bit and does
not implement an unbounded program. Lean proofs quantify over arbitrary
program lengths and every later visit.

## Physical record

Use the same score S, entrance tick T and boundary ray R as in the
count test. Write b = [S = 0]. Replace the entire NOR stream from R
onward with this sequence of 5,850-ray records.

| Segment | Width | Duration in Q periods |
| --- | ---: | ---: |
| Control latch `01000002312` | 240 | 14 |
| Entry adapter `0000000` | 98 | 5 |
| Signed Flow operation | 5,308 | 302 + charge digit |
| Exit adapter `002110212` | 204 | 12 |

Both adapters have equal duration for the two markers. The last one
restores the full extended marker needed by the next control latch.
A charge digit of 0, 1 or 2 changes the signed sum by −1, 0 or +1.
After the program, repeat the record with tables `2211` and `0011`
and a low literal. The west period is 5,850 cells independent of the
program and assignment. The east background is zero.

## Clock and marker

Number the visits from zero. Let c be the cumulative signed sum before
visit j, with c = 0 initially. Write t = T + 4,008j and
z = T − R − 1,842j. The live marker is at tick t + 12c and site
z + 12c. Each increment or decrement changes the transit to the next
record by twelve ticks. Every transit lasts between 3,996 and 4,020
ticks, even if the signed sum goes below zero.

| Quantity | Tick | Site |
| --- | ---: | ---: |
| Literal | 0 | −R − 5,850j − 1,323 |
| Actual control bit | t + 12c + 9 | z + 12c − 1 |
| Zero report when every preceding update was legal | t + 2,499 | z − 1,049 |

The marker clock tracks signed offsets. The fixed zero report uses a
nonnegative pulse count and requires no prior underflow. Neither is an
intrinsic halt alarm. In a separate diagnostic, changing only the live
control cell changes both the table row and the elapsed time when the
charges differ. All subsequent operations use the ordinary rule.

## An all-time intervention comparison

With an empty finite arithmetic program, change only the first control
cell at T + 9 in a separate run. The zero report at visit zero is high
in both runs. At every positive visit the two reports are opposite at
the **same site and tick**. These reports compare the ordinary count
with the count on the trajectory after one change. No intervention or
second trajectory participates in executing the ordinary program.

## Lean proofs and cost

The module prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotion`.
The namespace is `SixPulse.Command.Motion`.

| Module suffixes | Results |
|---|---|
| `Bridge`, `Stream`, `Pins` | Equal-duration adapters, infinite stream, literal site and periodic stock |
| `Run`, `Visit`, `Read` | `LiveAt.run` on legal prefixes, `timing` and `progress` with signed offsets, `intervention` on the marker clock |
| `Input`, `Layout`, `Orbit` | `Input.start`, `projection`, `budget`, `run`, `observe`, `signed`, `read`, `force` on ordinary rows |
| `Grow`, `Reverse` | `Input.autonomous`, `report`, `choose`, `forceReport`, `reversal` for every visit on the periodic tail |

The [initial count test](TWENTY_THREE_PRIME_FLAG.md) cost bound applies
with 5,850 rays per finite arithmetic instruction in place of the NOR
data charge. The bound includes the weighted score and compact count
literals. The periodic tail is fixed.

## Checks

The replay watches all candidate marker times in one native run.
It compares the exposed control, the register loaded after the entry
adapter, the register after arithmetic and the following exposed
control. It also samples the fixed zero report on legal prefixes.
No future instruction is constructed from a sampled value.

For one compact count bit, T = 14,638 and R = 22,554. With no finite
arithmetic program the first seven counts are 0 through 6 for a high
input and all zero for a low input. Flipping the live control at visit
two switches between growth and holding the current count. A second
test uses three independent instructions and a negative signed offset.
The first five sums are 0, −1, 0, 0, 1. Changing the second control
gives 0, −1, −2, −2, −1.

```sh
make orbit_fast preload_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_motion --count-inputs 1 --count 7 --flip 2
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_motion --count-inputs 1 --bit x 1 --bit y 0 --op x 0000 0110 --op x 1022 1001 --op y 1211 0101 --count 5 --flip 1
python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_motion
```
