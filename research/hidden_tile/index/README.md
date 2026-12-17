# One cell selects a stored bit for a fixed alarm

Install any binary word. Place one high at `390k + 137` to select
zero-based address k. For a finite word take all remaining entries
to be zero. The data layout is unchanged by the choice of address.

On every tick check for **1100110 at sites 2 through 8**. If the
selected bit is one, the first hit is at tick **919 + 2,652k**.
If it is zero there is no hit, even after arbitrarily many ticks.
The detector does not need the address, a date, or any prior rows.

[Alarm and retention proof](../../../Rule30/HiddenIndexAlarm.lean) ·
[Finite replay](hidden_tile_index.py) ·
[Independent tests](../../../tests/python/hidden_tile/test_hidden_tile_index.py)

```sh
python3 -m research hidden_tile_index 101 1
python3 -m research hidden_tile_index 101 2
python3 -m unittest tests.python.hidden_tile.test_hidden_tile_index
lake build Rule30.HiddenIndexRegister
```

For `101`, selecting address 1 gives silence. Selecting address 2
gives a first hit at tick 6,223. The replay checks a bounded interval.
Lean proves the all-time negative case.

## What the row contains

Start each 390-cell slot with fifteen copies of the 26-cell background
tile at phase 15, displaced two cells west. Tiles four and five carry
the stored bit. [The layout](../../../Rule30/HiddenIndexTape.lean)
gives the periodic continuation. The [single-site selection](../../../Rule30/HiddenIndexSelect.lean)
changes one zero to one. After two ticks this produces exactly three
differences at slot offsets 135, 138 and 139 from the unmarked tape
at phase zero. No other difference is introduced.

At the cut through the selected slot, two boundary sites agree at
every clock phase with the [two-input launch](../spark/README.md).
The [continuation proof](../../../Rule30/HiddenIndexJoin.lean)
makes all cells to their west agree forever, so an arbitrary suffix
of stored data cannot spoil the answer.

At the end of selection the [register](../../../Rule30/HiddenIndexRegister.lean)
has indefinitely many changing digits exactly on a selected one.
Every finite pattern on its first n digits recurs. On a selected zero
the whole row repeats in an eastward frame every 17 ticks. Unmarked
tapes with different data stay distinguishable at every time.

This is one read of a preinstalled address. The counter grows after
activation. It neither chooses the address nor decides the verdict.
Autonomous rewrites followed by further computed reads are open.
