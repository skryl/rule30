# A returned head can change the alarm at every active trial

[Two counters on one pulse train](TWIN.md) support five commands,
two scheduled zero tests and two experiments with data-dependent gains.

A separate [growing bank](BANK.md) retains arbitrarily many generated
register bits on one orbit. Its moving observations remain separate
from the stationary alarm below.

The [bounded two-counter compiler](COUNTER.md) carries the last
decrement decision through a physical return. Its stationary alarm
agrees with exhaustion of the five-rule source through the chosen
horizon. The previous test is omitted from the next stage.

The [two-page selector](PAGES.md) carries a generated address across
every letter. A single-site diagnostic at any undecided return
switches the entire remaining suffix.

See the [two-input gate and full NAND sequence](FOLD.md) for both
independent leading operands, the physical AND at tick 13 and the
variant that continues through every stage after a hit.

The [five-rule NAND fold](../station_fold/README.md) has a simpler
physical implementation when the two leading operands are zero.
Give it any finite word of data. If the first one has index k, counting
from zero, the first stationary alarm occurs at tick

```text
140039 + 208611k
```

A second report follows 69,537 ticks later. Appending any number of
further bits leaves both reports unchanged. Every all-zero word,
including the empty word, runs the same stationary oscillator forever.
It keeps admitting and rereading bits without a final appointment.

The [Lean theorem](../../../Rule30/BobbinRelaySource.lean) gives the
equivalence between exhaustion of the original five-rule source and
each of two physical alarms. The horizontal detector watches sites
−18,929 through −483. The vertical detector watches 18,080 consecutive
ticks at **site −850**. Dates above refer to the start of a match.
Both tests apply at every tick from initialization. No reader opens
or closes a listening window.

## Where the data and control meet

The [stationary return](../../hidden_tile/holly_four_station/README.md)
uses a four-slot register. Every 69,537 ticks it advances once. On
unsuccessful trials it cycles through `0100 → 1001 → 0010 → 0100`.
One trial takes three such turns. A copy command at the first turn
changes the path to `0100 → 1000 → 0000`. The oscillator misses a
high on each zero turn.

The [input layout](../../../Rule30/BobbinRelayLayout.lean) has a
common periodic western exterior and a blank eastern one. Define
`e(i) = −61787 − 208611i`. Letter i controls only sites from
`e(i+1)+1` through `e(i)`. A zero uses the endlessly circulating
baseline. A one selects the same interval of a template with just
one copy command at turn 3i. Each initial cell depends on at most
one input bit. Site `e(i)` always differs between the two choices.
The template varies with the address. Neither the location nor the
contents of an earlier strip depend on the total input length.

After the first one, the independently installed strips need no
longer form a legal continuation of the original programming scheme.
The [light-cone argument](../../../Rule30/BobbinRelayAlarm.lean) covers
the entire prefix through both reports, including the completion of
the second vertical word. Later behavior on those inputs is unspecified.

## The three generated commands

For each trial k through the first one, add `208611k` to these times.
The current data bit is d. All entries are ordinary raw Rule 30 cells.

| Tick | Site | Role | Value |
| ---: | ---: | --- | --- |
| 64,012 | 2,571 | Head of the four-slot return | 0 |
| 64,233 | 2,446 | Input complement | NOT d |
| 69,537 | 5 | Updated OR | d |
| 139,074 | 7 | Updated complement | NOT d |
| 140,365 | −850 | Clock pulse | NOT d |

The last three logic values before the pulse match three successive
NANDs of the fold. They give `101` on a miss and `010` on a hit.
Each value identifies a particular generated high on the five-rule
FIFO. A zero specifies phase 1 and appends `00100`. A one specifies
phase 3 and appends `0`. The [correspondence](../../../Rule30/BobbinRelaySource.lean)
preserves the order of these commands. It omits intervening source
commands and the stages after an already decisive input.

The [physical return](../../../Rule30/BobbinRelayTurn.lean) also shows
that at each trial k ≥ 2 the head is the bit admitted four turns
earlier. Its ordinary value is always zero at this contact. In a
[diagnostic copy](../../../Rule30/BobbinRelayReset.lean), changing
only that cell to one inverts the decision. A miss gives two reports
and a hit loses both. The copy makes the same three turns as the
ordinary experiment with exactly that one intervention.

## Scope

An arbitrarily late strip can affect the alarm, and adding more
capacity does not postpone a fixed early answer. The input stream
itself is supplied at initialization. The negative runs share a
single repeating bounded controller. This realizes a regular predicate
and a projection of selected FIFO commands. Autonomous production
of the request stream by the growing source queue remains open.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research.bobbin.relay.bobbin_relay 01 --scan
python3 -m research.bobbin.relay.bobbin_relay 01 --flip 1
python3 -m research.bobbin.relay.bobbin_relay 1 --source
python3 -m unittest tests.python.bobbin.test_bobbin_relay
lake build Rule30.BobbinRelaySource
```

The [replay](bobbin_relay.py) constructs only the initial portion
of the mathematically specified row required by its finite cone.
It uses the native runner and checks the stationary register,
scheduled spatial reports and pulse values. With `--scan` it
checks every vertical window through the second report. For `01`
the two starts are 348,650 and 418,187. The [tests](../../../tests/python/bobbin/test_bobbin_relay.py)
also check independent strip placement and both diagnostic directions.
The optional source replay runs separately and grows expensive quickly.
