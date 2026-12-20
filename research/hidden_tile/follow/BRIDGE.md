# A generated state drives the command field

The [site-zero construction](STATION.md) and the [period-34 field](PHASE.md)
can now run in series on one ordinary Rule 30 orbit.
One 1193-cell bridge serves every input. A computed bit determines
the first state on a fresh command tape. A further, independently
stored operand F makes this choice last for a whole clock period
or cancels it.

## What happens on the row

Write D = A OR B and E = D AND C. A ray j is physical site j + t
at tick t. The tick-zero positions below never depend on D or E.

| Initial region | Contents |
| --- | --- |
| Sites −544 to 43 | A, B and C in their original layout |
| Sites −1737 to −545 | A common bridge |
| Sites −3768 to −1738 | F as the command pair [NOT F, F] |
| Sites −5442 to −3769 | Two zero commands |
| Further west | Any number n of additional pair records |

The [loading proof](../../../Rule30/HiddenFollowPhaseBridgeInput.lean)
locates A, B, C and NOT F at sites 13, −133, −400 and −2097.
The eastern background is zero. All cells west of the records
are free for a receiver.

At tick 155 site zero reads D. At tick 375 it reads E. The
period-17 pulse then reaches ray −544 at tick 495 + 17 E. The
bridge translates the two possible arrivals into different
period-34 states at ray −1737.

| E | Arrival | State | F = 0, next arrival | F = 1, next arrival |
| --- | --- | --- | --- | --- |
| 0 | 1409 | Low | 4213 | 4213 |
| 1 | 1421 | High | 4213 | 4247 |

The next arrival is always low at ray −5442. The 12-tick difference
upon entering the F slot reflects the difference between the two
state phases. After that correction the slot adds 34 ticks only
when both E and F are high. This follows from the [command
table](PHASE.md) because entering high suppresses the first command.
If that command is a one, this consumes the only one in the slot.
If it is a zero, the next one still causes a second surcharge.

For another n records with k simultaneous ones, the terminal
ray is −5442 − 5736 n and its first clock departure occurs at

```
T = 4213 + 34 (E AND F) + 4342 n − 34 k
```

The [composition proof](../../../Rule30/HiddenFollowPhaseBridgeProduct.lean)
covers arbitrary record lists. The [bridge proof](../../../Rule30/HiddenFollowPhaseBridge.lean)
certifies the entire initial wait and the state at arrival.

## What controls the result

In a diagnostic run, assign just the cell at site zero and tick 155
to d. The later reading becomes d AND C. The same F slot and all
remaining records stay in place. The formula holds with d in place
of D, counting time from the original tick zero. Thus setting
C and F high makes the first reading control a full 34-tick
shift even after arbitrarily many subsequent records.

The second reading is a report of E. The earlier [single-cell
counterexample](STATION.md) cautions against concluding it alone
drives the bridge. The unmodified orbit uses the whole pulse.
This construction consumes fresh slots from a finite initial
row. It has yet to replenish the supply or recirculate the pulse.

## Replay

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_bridge 1 0 1 1 0110 1101
python -m research.hidden_tile.follow.hidden_tile_follow_bridge 1 0 1 1 0110 1101 --flip
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_bridge.py'
```

The accelerated replay scans three clocks for their first
disagreements and checks the actual state words. The two commands
above give terminal ticks 21,581 and 21,547 respectively.
Only the second command changes the cell at tick 155.

The [moving register](REGISTER.md) instead uses a fixed periodic
western background to retain one generated bit indefinitely.
