# A live arithmetic branch into the stationary trit

Import `Rule30.DoubleTapeTritCounter`. Names below are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit`.

The end of an arbitrary-width subtraction physically enables one
three-state instruction. At the collision the program counter (PC),
opcode and enable occupy four sites on one Rule 30 row. The following
script is identical for every outcome. All three PC values reach the
same stationary register after 404 ticks.

| PC | Sites −8, −7 | Disabled | Rotate (site −1 low) | Swap (site −1 high) |
| --- | --- | --- | --- | --- |
| 0 | 11 | 0 | 1 | 0 |
| 1 | 01 | 1 | 2 | 2 |
| 2 | 10 | 2 | 0 | 1 |

Site 0 holds the enable. The two enabled permutations do not commute.
Their compositions generate all six permutations. Under the documented
packet and controller hypotheses, `Hit.physical` gives the actual
transition from these four sites. `Hit.opcode` and `Hit.control` prove
the effects of changing a single site during the run. The 16-cell word
at sites −16 through −1 starts at 56225 for swap and PC 0. The three
control sites differ only at bits 15, 8 and 9 of that word.
The outgoing lane is independent of the high phase of the 305-cell
packet and of all higher cells.

## Arithmetic source and timing

`Counter.row k a m n d p s y` uses the physical counter of
[the arithmetic station](../station/README.md), a zero train of
length `d`, opcode `p`, PC `s` and continuation `y`. For
`a < 4^(k+1)` and `m ≤ n`, the geometric zero signal conditionally
subtracts one from `a`. Its final borrow is the enable
`(m = n) ∧ (a = 0)`. `Counter.arithmetic` certifies each arithmetic
opening through `n`. `Counter.physical` certifies all four control sites
and the resulting trit. `Counter.edit.clock` toggles just the geometric
wire, changing the enable to `(m < n) ∧ (a = 0)` through the same
borrow chain.

For an unmodified Compass record of magnitude `c ≥ 9n`,
`Marker.row` instead supplies the enable `9n = c`. Either source
supports an arbitrary later tape. A general guarded source can use
`Ready.ofPoint`. Its contact at tick `T` must expose one bit, a true
guard immediately to the right and the prescribed lower controller.
The bit reaches the 16-cell instruction after `8d` more ticks.

## Exact observer

Take `y = script P h` for ternary maps `P`. With `h = none` the
script continues indefinitely. With `h = some N`, it executes the
first `N` maps and terminates with a final delimiter. If
`d ≥ Station.Port.depth T`, `Counter.clock`, `Marker.clock` and
`Ready.clock` give the following equivalence for every tick.

* The fixed [trit detector](../three_sync/README.md) for state
  `z` fires exactly at `T + 8d + 404 + 3232i` when the PC after
  the arithmetic instruction and `i` further maps equals `z`.
  For a finite script only `i ≤ N` is allowed.

The inverse profile excludes the 16-bit fragment 57370 during setup.
The packet transition can overlap a first key only at multiples of
101. At those ticks site −28 is forced high and the key requires zero.

This construction makes one instruction data-dependent. A general
two-counter simulation still needs a way to supply later branches
from the same mutable counters and keep the PC in circulation.

## Replay

```sh
lake build Rule30.DoubleTapeTritCounter
python3 -m unittest discover -s tests -p test_double_tape_trit.py
python3 -m research double_tape_trit 0 0 0 2 120
python3 -m research double_tape_trit 0 0 0 2 120 --edit
```

The example starts with PC 2. The zero borrow test succeeds, rotation
produces PC 0 at tick 83534, and the following map produces PC 1 at
tick 86766. With the edit the PC stays at 2 before the map. The
Python replay checks all three detector words on each tick through
403 ticks after the last observation. `--short` uses 83 stages with
a numerical check of the earlier source history.
