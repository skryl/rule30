# Two independent one-cell controls

One literal 1,861-ray record accepts two bits at separate sites. Changing
only site −38 changes the forward count by one. Changing only site −41
changes the inverse count by one. Both ends are exact first departures
from a periodic pattern. The rest of the initial row is common.

| Input a | Input b | Forward count | Inverse count | Adjacent bits at tick 1,510 | NAND at tick 1,526 |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 84 | 12 | 00 | 1 |
| 0 | 1 | 84 | 13 | 10 | 1 |
| 1 | 0 | 85 | 12 | 01 | 1 |
| 1 | 1 | 85 | 13 | 11 | 0 |

The gains are measured relative to reference counts 84 and 12. This is
one joint update on four input rows. The construction leaves an arbitrary
common continuation behind the record. A reusable controller that renews
both inputs from the resulting counts remains open.

## Replay the four rows

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_joint
python -m unittest tests/python/bobbin/test_bobbin_relay_rail_twin_joint.py
```

The [replay](bobbin_relay_rail_twin_joint.py) uses the accelerated forward
runner when available. It samples two neighboring cells on every tick of
the front measurement. A separate parallel inverse sweep locates the rear
boundary. The tests also check that boundary by horizontal scans, compare
the Python and accelerated runners and change the unused tail.

## Where the data lives

Ray `i` is site `t − i` at tick `t`. At initialization, bit `a` is
encoded as its complement at site −38 and bit `b` as its complement at
site −41. Eleven ordinary ticks produce a trace starting with the common
trits `21202022102` at the cut after ray 55. The next inverse-scan trits
are `210` for bit zero or `0` for bit one of the second input. The
forward trace at the same cut supplies the other control.

The reference row at tick 11 contains the same record for all four
inputs. At its far end, after ray 1,916, count the full copies of
`020212121210212` in the inverse direction and of its reverse in the
forward direction. The rear ends in `22210221020200`. The front ends
in a cold trit. The markers start with a trit different from the next
expected pulse, which makes each count unambiguous.

## Which observations are physical

The orbit runs without edits. The theorem for the inverse count samples
ray 1,916 at tick `11 + 2^1917 − 181`. Its bit is high when the rear
count equals 12. The replay evaluates this observation by inverse scans.

The following separate checks use ordinary forward ticks and literal sites.

| Tick | Site | Bit |
| --- | --- | --- |
| 1,271 | −645 | a |
| 1,510 | −388, −387 | b, a |
| 1,525 | −391 | b |
| 1,526 | −390 | NAND(a,b) |

The first sample tests the front reference. The remaining samples give
the input bits or a function of them on these four starts. They do not
supply a general early zero test for arbitrary inverse counts. No sample
is a halt alarm.

## Proofs

- [Setup](../../../Rule30/BobbinRelayRailTwinJointBoot.lean) proves
  single-cell independence and restoration of the common program.
- [Forward boundary](../../../Rule30/BobbinRelayRailTwinJointFront.lean)
  verifies every tick through the first break.
- [Rear low](../../../Rule30/BobbinRelayRailTwinJointLow.lean) and
  [rear high](../../../Rule30/BobbinRelayRailTwinJointHigh.lean)
  certify the two inverse transitions.
- [Joint result](../../../Rule30/BobbinRelayRailTwinJointRun.lean)
  gives both exact counts, the unchanged continuation and scheduled samples.
- [Forward outputs](../../../Rule30/BobbinRelayRailTwinJointForwardBits.lean)
  proves the adjacent pair, the second input and NAND directly.
