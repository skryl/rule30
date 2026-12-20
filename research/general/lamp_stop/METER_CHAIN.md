# A changing instruction selects the next instruction

Two adjacent input bits feed a stationary controller and three
moving registers on one ordinary Rule 30 orbit. A three-bit
instruction `q` selects an operation on the two-bit register `s`.
On the next visit the newly written `s` helps choose the operation
on another two-bit register `u`. This repeats forever with fixed
periodic backgrounds. No intervention is part of the program.

## Run it

With `orbit_fast` and `hidden_tile_pin` built, use

```sh
python -m research.general.lamp_stop.borrow_toggle_chain 0 1 10
```

The first two arguments are the input bits `x,y`. The last is the
number of updates to **observe**. Increasing it leaves every cell
of the starting row unchanged. For a fixed stationary script, the
only cells that vary with the input are site 8 for x and site 7 for y.
The west alternates 1 and 0. From site 201 eastwards, the 20-bit word
`0x279ef` repeats with its least significant bit first.

At tick 1 site 7 is NOR(x,y). This starts the
[stationary controller](METER_OVERFLOW_STATION.md). Its default
one-READ program reports at tick 194 exactly for input 00. The
stationary detector excludes every other hit at every tick. Use
`--script RFR` to test the original bit, flip it, then test again.

At tick `T = 157 + 12288*k` observe sites T through T+8 as follows.

| Offset from T | Meaning |
|---|---|
| 0, 1 | High and low bits of u |
| 2, 3 | High and low bits of s |
| 4, 5, 7 | High, middle and low bits of q |
| 6 | Mode, x OR y |
| 8 | Key, NOT x |

The key and mode determine the
[three-bit instruction update](METER_OCTET.md). The old instruction,
key and mode select one of seven operations on s. They can keep it,
flip either or both bits, increment, decrement or negate modulo four.
Adding the old value of s to the selection supplies all eight maps
`u ↦ c ± u mod 4`. All 512 nine-site inputs have checked transitions.
A single orbit only visits a subset.

For the input 01, these are the first visits.

| k | Tick | q | s | u | Operation on s | Operation on u |
|---:|---:|---:|---:|---:|---|---|
| 0 | 157 | 7 | 3 | 3 | Flip high | Flip low |
| 1 | 12,445 | 2 | 1 | 2 | Decrement | Flip low |
| 2 | 24,733 | 5 | 0 | 3 | Flip high | Complement |
| 3 | 37,021 | 0 | 2 | 0 | Flip high | Flip low |
| 4 | 49,309 | 3 | 0 | 1 | Complement | Hold |
| 5 | 61,597 | 6 | 3 | 1 | Decrement | Flip low |
| 6 | 73,885 | 1 | 2 | 0 | Complement | Flip high |
| 7 | 86,173 | 4 | 1 | 2 | Hold | Flip high |
| 8 | 98,461 | 7 | 1 | 0 | Flip high | Complement |
| 9 | 110,749 | 2 | 3 | 3 | Decrement | Hold |

## Trace the effect of one generated bit

Visit 7 returns every 32 updates. In the ordinary run the control is
4, so s stays at 1. Change only the middle bit of q and it becomes 6.
Its instruction decrements s to 0. Both runs give the same intermediate
u = 0. To isolate the following choice, flip only the low bit of this
new s on separate copies.

```sh
python -m research.general.lamp_stop.borrow_toggle_chain 0 1 9
python -m research.general.lamp_stop.borrow_toggle_chain 0 1 9 --edit 7 3
python -m research.general.lamp_stop.borrow_toggle_chain 0 1 9 --edit 8 5
python -m research.general.lamp_stop.borrow_toggle_chain 0 1 9 --edit 7 3 --edit 8 5
```

Each diagnostic toggle happens **after** its tick is displayed.
The slot numbers run from the east, so slot 3 is site T+5 and
slot 5 is site T+3. The first intervention is at tick 86,173,
site 86,178. The second is at tick 98,461, site 98,464.

| Flip q | Flip s | q used on visit 8 | s used on visit 8 | u on visit 9 |
|---|---|---:|---:|---:|
| No | No | 7 | 1 | 3 |
| Yes | No | 1 | 0 | 0 |
| No | Yes | 7 | 0 | 0 |
| Yes | Yes | 1 | 1 | 3 |

Both possible intermediate instructions give the same relationship.
When the generated s is zero the next u is zero. When s is one the
next u is three. Changing s alone reverses the result in either row
of that comparison.

## What the proofs cover

* [Wide.command](../../../Rule30/LampStopBorrowToggleContactOctetWide.lean)
  and [Chain.route](../../../Rule30/LampStopBorrowToggleContactOctetChain.lean)
  are the full instruction tables. The kernel checks 128 parallel
  lanes at a time, with two guard bits on each lane.
* [Aligned.update](../../../Rule30/LampStopBorrowToggleContactOctetChainClock.lean)
  advances any nine-site word on this timing source. The alignment
  needed for the next step persists.
* [Chain.simultaneous](../../../Rule30/LampStopBorrowToggleContactOctetChainTurn.lean)
  gives every forever-repeated moving observation together with the
  stationary NOR report.
* [Chain.causal and Chain.future](../../../Rule30/LampStopBorrowToggleContactOctetChainSelect.lean)
  establish the four outcomes at visit `32*m + 7` for every m, and
  the subsequent trajectory for any number of updates.
* The [timed version](../../track/spool/spindle_axle_dial_meter_turn.md)
  uses a finite pad train and pulse in place of the periodic east.

The three registers have finite width and the data connections
go from q to s to u. Only the initial NOR reaches the stationary
alarm in this construction. Reading a later moving register would
require a moving observer. A general computation would also need a
way to route newly written information back into future control.
