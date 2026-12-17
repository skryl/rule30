# Stored results choose the next physical read

[Relay.feedback](../../../Rule30/PentaTollEastStrikeGridFifoRelayControl.lean)
feeds a computed bit back into the next operation. A low selects the
early pickup and a high selects the late pickup. At the next decision
the old and new values are simultaneously present in one eight-cell
packet. Each of the four input pairs can independently request a
stored zero, a stored one or a stop. The [physical map](../../../Rule30/PentaTollEastStrikeGridFifoRelayPath.lean)
implements all **81 tables**, preserving the separate empty state.

## What the cells do

Set `B = 524288`. Each command occupies three slots, starting at
tick `3*B*j` for command number `j`. The state is either a bit or
empty. Sites 5 and 7 at that boundary show presence and the stored
bit respectively. Changing an initial zero to one changes only
site 7. All subsequent observations are on the unedited Rule 30 row.

| Slot | Observable behavior when live |
| --- | --- |
| `3*j` | For a stored zero, capture site 168 at offset 69,108. |
| `3*j+1` | For a stored one, capture site 168 at offset 69,108. Otherwise preserve the early answer. |
| `3*j+2` | At the boundary, site 7 holds the previous bit and site 3 holds the selected pickup. Apply the current table. |
| `3*j+3` | At the boundary, site 5 shows presence and site 7 supplies the next choice. |

The syntax of a table is four characters in order `00, 01, 10, 11`
with the stored bit listed first. The character `-` requests stop.
For example, `1110` computes NAND. The table `01--` copies the pickup
on a stored zero and stops on a stored one. An ultimately periodic
sequence of such commands specifies a physical western controller.
The initial eastern patch is arbitrary from site 8 onwards, followed
by zeros.

For any Boolean table without stops, [Relay.chain](../../../Rule30/PentaTollEastStrikeGridFifoRelayControl.lean)
proves a feedback recurrence forever. Write `a` for the site-7 value
at command boundary `j`. At the next command boundary the site-7
value is the table applied to `a` and the live site-168 value at

    B * (3*j + a) + 69108.

Thus each choice of next read uses the previous physical computation.
No input bit is supplied between commands. This is finite live storage.
The fresh samples come from the actual eastern orbit, with no proof
that arbitrary infinite sample streams can be prescribed.

## Stop and detection

Empty remains empty. The stopping command itself is quiet. Its
final packet lands in state 0 on either of two possible late route
labels. [Relay.exactTimes](../../../Rule30/PentaTollEastStrikeGridFifoRelay.lean)
characterizes the fixed plate at all raw ticks. It fires at
`B*k+69537` exactly when the stored state at command `k/3` is empty,
using integer division. It never fires elsewhere. The first report
after a stop is therefore strictly after the slot that performed
the stop. [Relay.listener](../../../Rule30/PentaTollEastStrikeGridFifoRelayControl.lean)
guarantees another report within one slot of any later arrival.
The stationary 18-sample test and the moving one-cell path on a
blank east detect the same empty slots.

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_relay 1110 01--
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_relay -v
```

The [raw replay](penta_toll_east_strike_grid_relay.py) checks all
three packet boundaries, selected value, full plate and pin. The
[finite tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_relay.py)
enumerate all 81 tables on all occupied and vacant packet states.

## One encoding for both choices

[Relay.firmware](../../../Rule30/PentaTollEastStrikeGridFifoRelayFamily.lean)
fixes one of the 16 Boolean tables. Its periodic western tail, the
whole initial west, and the blank eastern tail work unchanged across
all patches. For input `a :: u`, the first bit sets site 7 and `u`
occupies consecutive sites from 8. The item retained across a
command is **one bit**. The table controls the operation. The two
possible pickup times refer to this same evolving row. Neither
arbitrarily many queued bits nor an arbitrary stream of future
pickups follows from this recurrence.

The raw run of `1110 01--` starts low. The first command takes a low
in slot 0 and writes a high in slot 2. The second takes a high in slot
4 and stops in slot 5. The full plate and pin first agree on a report
in slot 6.
