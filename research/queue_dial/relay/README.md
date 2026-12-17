# A generated head that sends a Canal packet

On the [prepared Dial installation](../overview/README.md), the last bit of
the direct five-sample guard also sends a packet west. The packet
can be read at **every fixed station −164 − 41n** by watching for
three consecutive lows on one cell. At each station the reading
begins at initialization. No phase or launch count is supplied.

| Input | Generated contact | First packet at −164 − 41n | First `000` ends |
|---|---|---|---|
| `1` | tick 17 at site 0 | 539 + 129n | 540 + 129n |
| `10` | first phase-one launch at tick 33 is a miss | never | never |
| `1`, diagnostic clear at contact | one generated bit cleared at tick 17 | never | never |

These are many receivers on the **same trajectory**. The positive
start is the prepared patch that synchronizes the two complete
rows except for the generated head. The direct single-pin start
does not have this guarantee.

## Contact at an arbitrary place and time

Suppose that at a contact at site b every cell strictly west of b
matches the [Canal](../../watch_head_canal/overview/README.md) medium at phase 5 relative
to b. The next cells east of b have packed value 24, least
significant bit first. Nothing farther east is prescribed.

* A high at b and 18 context cells force the standard packet
  `0xadb` at b − 41 after 135 ticks. It is the first `01` there
  from contact. Each additional link takes 129 ticks.
* A low at b and 11 context cells keep b and every western station
  silent forever. This includes the result of clearing just the
  high in the first case on a diagnostic copy.

The high proof admits either incoming bit at each ordinary tick. At
tick 47 its remaining possibilities fit inside the ordinary Canal
crossing at tick 41. The low proof enters the closed set in eight
ticks. The detector never reads the context cells.

Both context lengths are **sharp for these two prefixes**. With
a high, flipping cell b + 18 on the zero continuation keeps
b − 41 and all further stations silent forever. With a low, setting
cells b + 11, b + 14 and b + 17 on the zero continuation instead
produces the packet at b − 41 after 161 ticks. Both examples
preserve all required cells up to the omitted last context bit.

## Scope

The interface itself has no date parameter. The prepared Dial pair
reaches it at a fixed tick. Increasing n increases travel distance
only. A sender for general cyclic tag computation still needs to
produce such a contact when a genuine first mark occurs at an unknown
time, without false signals from previous writes or infinite live runs.

[Contact and packet](../../../Rule30/QueueDialRelay.lean) ·
[Ordinary ticks and veto](../../../Rule30/QueueDialArrival.lean) ·
[Sharp widths](../../../Rule30/QueueDialWidth.lean) ·
[Finite replay and certificate generation](queue_dial_relay.py)

```sh
lake build Rule30.QueueDialWidth
python3 -m unittest discover -s tests -p 'test_queue_dial*.py'
python3 -m research queue_dial_relay --station 250
python3 -m research queue_dial_relay --certificates
```
