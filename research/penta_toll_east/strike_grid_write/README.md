# A generated pair writes a new symbol

[Write.writes](../../../Rule30/PentaTollEastStrikeGridFifoOverwrite.lean)
recovers every bit of a prescribed binary payload at site 7, followed
indefinitely by live Rule 30 pickups. It works when the original
[append queue](../strike_grid_append/README.md) generates a
pair. If the original queue contains only zeros, the same hardware
never writes a symbol. The presence bit at site 5 distinguishes a
written zero from an empty slot.

## One physical operation

Let `B = 524288`. The queue begins with the arbitrary finite word
`p`. Its first high appends `11` behind the unread original suffix.
After exactly `p.length` removals the queue is either `11` or empty.
Only then do the [overwrite commands](../../../Rule30/PentaTollEastStrikeGridFifoWritePath.lean)
begin. Each command consists of three bits `r,l,h`.

| Input | Result after one slot |
| --- | --- |
| `11` | A singleton `l` for a low pickup or `h` for a high pickup |
| `1` | `11` |
| `0` | `11` if `r = 1`, otherwise empty |
| empty | empty |

The first row consumes **both cells together**. This is an overwrite
operation beyond ordinary one-symbol FIFO removal. The pickup used
in slot `k` is the cell at site 168, tick `B*k+69108` on the same
unedited orbit. A command can copy it, invert it or write either
constant. The eight commands all use the same terminal card. Their
last eight route instructions differ.

[Write.update](../../../Rule30/PentaTollEastStrikeGridFifoWrite.lean) proves
the list law for every terminal command. For each eventually periodic
schedule there is an encoding with an arbitrary finite eastern patch
beginning at site 8. Changing only site 7 at startup toggles the first
original head while keeping the entire suffix, schedule and eastern
patch fixed. In particular, `0` and `1` followed by the same number of
zeros distinguish no generation from generation after any chosen delay.

## Payload followed by live traffic

For a finite payload `w`, set `r = 1` throughout. The two commands
at offsets `2*j` and `2*j+1` from handoff force `w[j]` when present.
Thereafter every command is `101`. For `k = p.length + 2*j`, the
following observations at the next slot boundary hold exactly.

* Site 5 at tick `B*(k+1)` is high iff `p` contains a one.
* If site 5 is high, site 7 at that tick equals `w[j]` when present,
  then site 168 at tick `B*k+69108` for every later write.
* Otherwise site 7 is low and the fixed empty detector fires in every
  slot from handoff onward.

The prescribed payload and original input suffix are in the western
schedule. There is no assumption that later live values can be
chosen independently. A single raw pickup at a fixed offset can
also be used as the only source from the first visit.

## Stopping after a written zero

[Write.strict](../../../Rule30/PentaTollEastStrikeGridFifoOverwrite.lean)
uses the constant command `001`. A pair copies the live pickup into
a singleton. A one restores the pair, and a zero drains. A pickup made
while a singleton occupies the packet is ignored. For every tick `t`,
`Plate.alarm` fires exactly at

    t = B * (p.length + d) + 69537

where either the input has no one or some pickup at slot
`p.length + 2*i` was low with `2*i + 2 ≤ d`. The newly written zero
therefore occupies an entire slot with no report. Signals repeat
forever after it drains. The detector is the same fixed 118,695-cell
spatial word as on the append queue. [Write.pulse](../../../Rule30/PentaTollEastStrikeGridFifoWrite.lean)
also gives the 18-sample stationary test. With a blank east the
[one-cell path](../../../Rule30/PentaTollEastStrikeGridFifoLeap.lean) accepts
a high at −8 when `t mod B = 69556`, reading `t+8` at other ticks.

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_write 1 --payload 01 --count 7
python -m research penta_toll_east_strike_grid_write 0 --payload 01 --count 2
python -m research penta_toll_east_strike_grid_write 1 --consume --count 4
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_write -v
```

[The replay](penta_toll_east_strike_grid_write.py) checks the
current packet, pickup, fixed spatial word, pin and next packet on
the raw Rule 30 cone. The first command above visits queues
`1, 11, 0, 11, 1, 11, 0`. The last zero comes from the live pickup.
Changing the original head to zero gives the empty report in slot 1.
[The tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_write.py) check
all eight route tables, both raw bit values and all four packet
states, then enumerate every programmed payload through length eight.

[Block writes](../strike_grid_block/README.md) replace the
trigger pair by an arbitrary prescribed prefix and one live trailing
bit. [Dual](../strike_grid_dual/README.md) collects a second
live answer and applies any two-input truth table.
