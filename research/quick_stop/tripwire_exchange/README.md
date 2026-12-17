# The moving queue sends a stop packet

[See the first packet](https://rule30.computer/#circuits?demo=growth&mode=exchange&t=770) · [Remove the signal](https://rule30.computer/#circuits?demo=growth&mode=exchange&word=101&t=770) · [Restore the early alarm](https://rule30.computer/#circuits?demo=growth&mode=exchange&word=101%2F1&t=846)

The moving queue generates `100` on tick 154. On tick 770, the first
`0101` arrives at sites 28 through 31. The stationary queue finishes
one ordinary lap, writes `10` on tick 792 and empties at 825. Site 3
reports exactly once, on tick **846**, by completing the vertical
word `11101`. This run starts from one row and uses only Rule 30.

This time, the packet arrives while the receiver can still keep going.
Changing just site 219 in the moving queue's generated data prevents
that packet at tick 770. The two histories agree at **every site
through 28 on every tick through 770**. Exchanging only the three
different packet sites at tick 770 exchanges the alarm times.

Both histories eventually report. The result shows how generated
data control an earlier alarm. The moving program has no established
halt on this tick. Detecting arbitrary cyclic-tag halts and remaining
quiet forever on nonhalts are still open.

## Reading the run

Start with the [eleven-tick field](../free/README.md) through
site 0. Place `0x30832567de20a432328e` low bit first at site 1 and
use zeros farther east. The moving [Beat](../beat/README.md) program
has appendants `1` and `100`. On tick 4 it reads one at site 77. On
tick 22 it reads the generated one at site 93. Its new tape on tick
154 is `100` at sites 224, 220 and 219 in that order.

At the same time, the stationary [Tripwire](../tripwire/README.md)
queue alternates between `1` and `11` every eleven ticks. A change
in the singleton's write from `11` to `10` drains that queue. Site 3
follows `10101111100` until an extra high arrives 21 ticks after the
first empty tape.

| Data at tick 154 | Sites 28–31 at 770 | Ordinary laps | Write 10 | First empty | Alarm |
|---|---|---:|---:|---:|---:|
| 000 or 100 | 0101 | 36 | 792 | 825 | 846 |
| Other six words | 0010 | 38 | 836 | 869 | 890 |

Only `100` is generated on this initial orbit. Each alternative is
a diagnostic copy with just the three data sites assigned at tick
154. The early packet therefore implements NOR of the last two bits
on these eight inputs. No earlier tick of any copy contains `0101`
at this location.

## Exchanging the packet

At tick 770, fix any of the eight histories. Set only sites 29
through 31 to `101` or `010`. Site 28 is already zero. Leave the
whole remainder of the row untouched. With `101`, every copy reports
at 846. With `010`, every copy reports at 890. In particular both
causal directions work even though the eastern continuations differ.

The quiet setting at tick 770 starts a valid receiver with three
consecutive writes of `11`. The early setting matches the
[phase-independent release theorem](../tripwire_pulse/README.md)
at that opening. That theorem allows an arbitrary eastern continuation
beyond the packet and guarantees an alarm within 98 ticks. The exact
dates above are specific to the exhibited continuations.

## Verification

* [Beat](../../../Rule30/QuickStopTripwireExchangeBeat.lean) verifies the
  moving program, physical taps, commands and generated tape.
* [Facts](../../../Rule30/QuickStopTripwireExchangeFacts.lean) and
  [Rows](../../../Rule30/QuickStopTripwireExchangeRows.lean) check the packed
  Rule 30 evolution and the exact support of each assignment.
* [Match](../../../Rule30/QuickStopTripwireExchangeMatch.lean) checks the
  site-28 traces on every tick. The local rule then proves equality
  everywhere farther west.
* [Path](../../../Rule30/QuickStopTripwireExchangePath.lean) verifies the loops,
  final commands and unique site-3 event.
* [Result](../../../Rule30/QuickStopTripwireExchangeResult.lean) ties the
  original run to the eight data and sixteen packet controls. The
  theorem `guard` verifies the live arrival conditions. The theorem
  `actual` covers the unmodified orbit.

```sh
python -m research quick_stop_tripwire_exchange
python -m unittest discover -s tests -p 'test_quick_stop_tripwire_exchange.py'
lake build Rule30.QuickStopTripwireExchangeResult
```
