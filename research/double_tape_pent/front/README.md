# Five returning phases across blank intervals

A single fixed sender and reader transport all five packet states
across arbitrarily wide blank intervals. The leading edge writes one
bit of a new 19-cell command. The other phase bits survive separately,
so the next operation can retain a second live bit of state.

Varying only the lengths of these gaps programs every one of the
3125 maps on the [stationary pentad](../overview/README.md). Each map
takes exactly **41,126 ticks**. No pending data digit changes in this
compiler. The receiver is the same 64-site word for every sequence of
maps, with fixed period-101 western stock and a blank eastern tail.

Import `Rule30.DoubleTapePentFrontEdit`. The names below are relative
to `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front`.

## Crossing and contact

Write k = 4 + 4n + r with r in {0, 1, 2}. A packet starts at site j.
The sender command 441872 recodes it in thirteen ticks. At this time
the pending digit d is at j − 8 − 2k and the leading word begins at
j − 6. All 2k + 1 cells in between are low.

| Tick from entry | Site | Reading |
|---:|---:|---|
| 0 | j | Eight-cell packet with label s |
| 13 | j − 6 | Recoded leading word of 8 to 11 cells |
| 13 + k | j − 6 − k | One of five distinct arriving words |
| 14 + k | j − 7 − k | New bit w = d XOR (s < 3) |
| 66 + k | j − 30 − k | Next eight-cell packet |

The leading words after 4, 5 or 6 westward ticks have period dividing
four in this frame. `launch`, `travel`, `distinct` and `spacing`
establish the crossing, including independence of all higher cells.
The arriving word is still distinguishable for each fixed distance.
The low bit is only the class test s < 3.

The physical command is 66332 + 262144w. It is followed by 467330,
364618 and 140453. Here are the resulting packet labels in input order
0 through 4.

| r | d = 0 | d = 1 |
|---:|---|---|
| 0 | 4 3 1 2 0 | 1 2 4 0 3 |
| 1 | 3 1 0 2 0 | 2 4 2 0 3 |
| 2 | 1 0 4 2 0 | 4 2 1 0 3 |

Each row of this table uses exactly the same sender and reader.
`Cell.accept` allows an arbitrary replacement beyond the arriving
bits. Flipping only w changes the resulting packet for **all** five
states at all three offsets. `Cell.switched`, `Cell.changed` and
`returned_edit` prove that this changes the selected transition while
preserving the complete downstream tape and return time.

## Programming with spacing

A train is a finite sequence of contacts between a single release and
return. Each contact consumes 96 + 2k lower cells, moves 30 + k cells
west and contributes 366 + 11k ticks to the full trip. `chain`, `pin`
and `send` prove the contact and return laws. The total duration is
5836 plus the sum of these contributions.

In `Geometry`, every d is 1. Three contacts with offsets (0,0,2),
(2,0,0) or (1,0,1) have the same total width and duration. The first
two operations are permutations and the third has rank four.
`triple_shape` and `gate_eq` give these concrete actions.

The general compiler uses nine short programs for the keys of
`Five.Maps`. Eight programs have 17 gaps and one has six gaps with
an extra 412 ticks of travel at the first gap. The offsets and extra
multiples of four are chosen so that each key contributes exactly
7058 ticks. The existing five-key library then gives any map in
5836 + 5 × 7058 = 41126 ticks. `constant`, `time`, `action` and
`transfer` establish the uniform result.

This is a statement about the **operational** instruction sequence.
The number and lengths of gaps specify the program. The triangular
inverse used to prepare the initial lower row can change many cells
when the geometry changes. A single-site edit controls the freshly
formed command during the actual orbit.

## Finite alarm

`Alarm.table` handles any finite sequence of the compiled maps.
`Alarm.first`, `Alarm.detect` and `Alarm.output` also work for arbitrary
finite trains. A first hit occurs at the stated date exactly when the
last phase is zero. A negative instance never hits. On a positive
instance the theorem concerns the first hit. `Alarm.Edit.single`,
`before_quiet`, `first` and `detect` prove the corresponding intervention
claims with no unaccounted interval before or after the edit.

```python
from research.double_tape_pent.front.double_tape_pent_front import Cell, Train, replay, table
from research.double_tape.remote.double_tape_remote import patch

t = table((1, 2, 3, 4, 0))
assert t.period == 41126
assert [replay(t, q)[0] for q in range(5)] == [1, 2, 3, 4, 0]

p = Train([Cell(4)])
board = patch([p], 1)
position = next(p.contacts(station=board.station))
assert board.first() == 1302744
assert board.first(flip=position) is None
```

The test suite checks all maps symbolically, replays complete raw
crossings and stationary returns, and measures the terminal bit after
a command edit. The longer example above also scans every tick through
the possible first hit.

```sh
lake build Rule30.DoubleTapePentFrontEdit
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_pent_front.py -v
```

The advancing program is preloaded. Five labels give finite control.
Maintaining and revisiting an unbounded set of written digits remains
a separate requirement for a universal two-counter construction.
