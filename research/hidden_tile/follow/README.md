# Reading a second bit at a stored address

[Next experiment · Generate the address with an AND gate during the run](COMPUTED.md)

One cell requests a lookup. Three disjoint parts of an 80-cell record
hold an address A and two bits B and C. On an ordinary Rule 30 run,
the reached address chooses **B if zero, C if one**. The same fixed
193-cell detector watches every row. With no request it stays silent
forever and the storage repeats every 17 ticks in a moving frame.

For example, load B = 1, C = 0. The detector reports at tick 10,274
if A = 0, and stays silent forever if A = 1. The receiver, request
pin and locations of the two entries are identical in both runs.
The [proof for all ticks](../../../Rule30/HiddenFollowAlarm.lean)
covers every choice of the four bits.

## What happens on the line

Choose any integer n ≥ 149 and set j = 10n − 3. The first site j
is a guard. Offsets 1 through 80 hold the record. To encode a one,
complement the following offsets of the same base word.

| Input | Offsets from j |
| --- | --- |
| Request Q | 76 |
| Address A | 79, 80 |
| Entry B | 44, 47, 48 |
| Entry C | 10, 11, 12, 13, 15, 16 |

The [initial word and gate proof](../../../Rule30/HiddenFollowRecord.lean)
give the literal bits. Three fixed 26-cell tiles follow the record.
The two sites beginning at j + t present **identical pairs on all
16 runs** for ticks 0 through 61. This common sequence prepares the
western [receiver](../turn/README.md) by inverse Rule 30 steps. The
receiver uses only n and the sequence. Its construction never uses
the request, address, stored bits or result. The left exterior has
period 2 and the right exterior has period 26.

| Tick | Physical site | Value |
| ---: | --- | --- |
| 0 | j + 76 | Q |
| 1 | j + 81 | A |
| 10 | j + 58 | NOT B |
| 36 | j + 52 | NOT C |
| 61 | j + 63 | Complement of the output |
| 62 | j + 62 | Q AND the selected bit |

The [alarm](../../../Rule30/HiddenFollowAlarm.lean) tests sites
−194 through −2 on every tick. It reports once at 68n + 142 if the
output is one and never otherwise. The sample times in the table are
for understanding the run. The detector uses no timer.

## Can the entries actually change the verdict?

[Single-cell sensitivity](../../../Rule30/HiddenFollowSwitch.lean)
compares unedited runs. For each of the three stored bits, reversing
only that input leaves the two **entire rows** different at exactly
one site at its listed tick. Thus the corresponding one-cell flip
on a diagnostic copy produces the entire future of the other input.

* Changing the address cell at tick 1 changes the alarm exactly when
  B and C differ and a request is present.
* With a request, changing the tick-10 cell changes the alarm exactly
  when A = 0. Changing the tick-36 cell does so exactly when A = 1.

Both candidate entries exist on both branches. This is a physical
multiplexer. The proof establishes which value controls the alarm,
without claiming that the other entry is never touched.
[Unrequested storage](../../../Rule30/HiddenFollowIdle.lean) retains
all three bits past arbitrarily many returns on the eastern half-line.

## Replay

From the repository root run

```sh
make hidden_tile_pin orbit_fast
python3 -m research.hidden_tile.follow.hidden_tile_follow 0 10
python3 -m research.hidden_tile.follow.hidden_tile_follow 1 10
python3 -m research.hidden_tile.follow.hidden_tile_follow 1 10 --flip address
python3 -m unittest tests.python.hidden_tile.test_hidden_tile_follow
lake build Rule30.HiddenFollowIdle
```

The first two runs give a hit and a miss. The third is a separate
intervention at tick 1. It restores the hit. The replay checks a finite
interval. Lean proves the infinite negative cases.

This lookup has two possible destinations in one record. The address
starts as an input and the receiver operates once. The [earlier indexed
tape](../index/README.md) uses another layout with an arbitrary
preselected index. The [computed variant](COMPUTED.md) generates the address from
two operands. Fresh writes and repeated reads over unbounded storage
remain open.
