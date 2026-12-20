# Two computed indices reach one fixed station

Choose two query masks F and G of length n. Store n records, each with
two m-bit operands A and B and m+1 independent payload bits P. Both n
and m are arbitrary. Number the rows and columns from zero.

1. The first simultaneous one in F and G determines row k.
2. Within row k the count s of positions where A and B are both one
   determines the column.
3. The first of two 17-bit words at sites −247 through −231 reports
   P[k][s]. Its leftmost bit is the result. Without a match in the
   first step neither word ever appears.

The observer need not know the row, column or date. It only watches
the same 17 sites on each tick. The two possible words, in increasing
site order, are `01000000100101100` and `11101010101011101`.

## Example

Run from the repository root with `orbit_fast` built.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_path 11 01 0,1,00 1,1,01 --diagnostic
```

The query skips row 0. In row 1 both inputs are high, so the wave
selects column 1 and reports one. The AVX-512 replay observed the
first marker at tick 1,197,335. A second cell at site −383 was zero
383 ticks later. Flipping only the reported bit on a separate run
changed that later cell to one. No such edit occurs in the lookup.

## Why timing selects a cell

The [query converter](PAIR.md) receives the first matching pair. Its
slots are spaced to insert a delay of 340 ticks per slot. For record k
use slot `300m + (549m + 10)k`. Empty slots carry two zeros. This layout
depends on dimensions and coordinates alone.

Each record uses the following [ordinary commands](../../../Rule30/HiddenFollowPhase.lean).
The command strings run from east to west. A pair such as `a !a` always
occupies 2,031 cells. A and B have separate physical fields.

| Region | Encoding | Width | Ticks |
| --- | --- | ---: | ---: |
| Front, per operand pair | 59 copies of `a !a 1 !b b 0 0`, then `1 0 0` | 411,738 | 309,738 + 2,006 ab |
| Per payload bit d | `!d d 1 1 0 1 0 0` | 8,124 | 6,118 |
| Back, per operand pair | 59 copies of `!a a b !b 0 0`, then `0 0` | 340,098 | 257,444 − 2,006 ab |
| End | `1 0 0 1 0 0` | 5,736 | 4,342 |

In a frame moving right one site per tick a payload takes 8,124 sites
and 6,118 ticks. Each payload therefore shifts its tap **2,006 sites
west** in ordinary coordinates. Each positive product supplies exactly
2,006 extra ticks of rightward motion. The two effects cancel at
column s. Complementary timing in the back of each record makes its
total duration independent of either operand. The pulse crosses all
earlier records without changing the chosen row.

The [date equation](../../../Rule30/HiddenFollowPathSlice.lean) gives
an independent check on where the marker appears.

```text
t = 3653 + 411738m + (759960m + 13860)k + 8124s
```

## Scope and proof

The detector uses the first marker. A report exists exactly
when the two query masks intersect, independently of the returned bit.
The later use of that bit is physical. It has yet to drive a third
address on this construction. All records are consumed in order.
This is a finite initialized store with a dynamic readout. It does
not supply recurrent writable storage or a universal machine.

* [Guard](../../../Rule30/HiddenFollowPathGuard.lean),
  [idle exclusion](../../../Rule30/HiddenFollowPathDark.lean) and
  [station](../../../Rule30/HiddenFollowPathStation.lean) prove the
  first-hit property for arbitrary ordinary commands before a tap.
* [Words](../../../Rule30/HiddenFollowPathWords.lean) and
  [slice](../../../Rule30/HiddenFollowPathSlice.lean) prove the two
  phases of each selector balance across arbitrary records.
* [Install](../../../Rule30/HiddenFollowPathInstall.lean) and
  [query](../../../Rule30/HiddenFollowPathQuery.lean) handle arbitrary
  streams with all earlier ticks, the later raw cell and the diagnostic.
* [Finite](../../../Rule30/HiddenFollowPathFinite.lean) fixes both
  exterior periods and absolute phases for every input. The western
  period is 40,596 and the eastern period 390. At most 795 padding
  commands align the western side.
* [Pins](../../../Rule30/HiddenFollowPathPins.lean) identifies raw
  operand and payload sites and both disjoint query masks in the
  initial row.
* [Replay](hidden_tile_follow_path.py) installs the ordinary commands
  without evaluating a match or a product. It scans for both words up
  to the maximum date for the dimensions.

```sh
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_path*.py'
```
