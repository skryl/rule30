# One station reads a table at a computed address

Load n pairs of bits and a separate table of n + 1 bits. The [Braid
reader](../braid/README.md) chooses one operand from each pair.
The choice also controls [two delays](../pace/README.md) before
the next record. Let h count the high choices.

Watch sites 0 through 9 at every tick for `0011110100`. Thirteen ticks
after its **first** appearance, site zero holds **table[h]**. The same
rule works for every length, every table and either initial address.
No external process selects a bit or measures a delay to compute h.

## An example

```sh
make orbit_fast
python3 -m research quick_library_lookup 0 0011 00 01 01 --extra 5
python3 -m research quick_library_lookup 0 0011 10 01 01 --extra 5
```

The first argument is the initial address. The next is the table in
order from entry zero. Each remaining pair supplies two operands.
The two runs differ at just one physical site.

| Selected operands | Index | First contact | Site zero 13 ticks later | Next five moving reads |
|---|---:|---:|---:|---|
| 0 0 0 | 0 | 6,215 | 0 | 0 0 0 0 0 |
| 1 1 1 | 3 | 5,927 | 1 | 1 0 0 0 0 |

The same example works at arbitrary width. After the first pair,
repeat `01` any number of times. The initial difference then selects
the two ends of a table that can be arbitrarily long.
[The input and output theorems](../../../Rule30/QuickLibraryLookup.lean)
cover every table, including ones with equal bits at the two ends.

## Why the station reads the selected entry

Each waiting cell moves east one site per tick and repeats internally
every twelve ticks. From west to east the patch has `20n + 6` table
cells, the merge tile, the operand pairs and delays, and a launch.
Entry i occupies 96 sites. Only offset 85 depends on the bit stored.
Cells above n are blank, and the western background repeats the blank
cell. The east is all zeros.

The [approach](../../../Rule30/QuickLibraryLookupScan.lean) takes
`95 + 480n − 24h` ticks to reach the table. The pulse is then at
`24(5 + 20n − h)`. Each cell takes 72 ticks and moves the pulse 24
sites west, for either stored bit. Crossing `5 + 20n − h` cells
leaves exactly `h + 1` cells and puts the pulse at site zero.

Thus the first contact is at tick `455 + 1920n − 96h`. Earlier
appearances are excluded by [all quiet alignments](../../../Rule30/QuickLibraryLookupQuiet.lean)
and [every intermediate row near the station](../../../Rule30/QuickLibraryLookupNear.lean).
One tick after contact the literal is at site −10. After thirteen
ticks sites −1 and 0 hold the complement and the literal. With the
same cell still receiving the ordinary waiting clock those two sites
would hold 1 and 0 for either literal. Both statements about this
[gate](../../../Rule30/QuickLibraryLookupCell.lean) hold for arbitrary unknown
cells beyond the pulse.

## Later reads

1. Follow the [outgoing pulse](../../../Rule30/QuickLibraryLookupStream.lean).
   Every 72 ticks, 24 sites farther west, another cell supplies the
   next output. The addresses are h, h − 1, …, 0 and then the periodic
   blank tail. This gives infinitely many moving contacts.
2. Follow the [original question](../../../Rule30/QuickLibraryLookupReplay.lean).
   The entire finite question and table recur on the same orbit.
   At those returns the computation runs again, including all decisions
   and the lookup. These sufficient return times grow exponentially
   with input length and the observation site moves east between runs.

A first contact can report either zero or one. The construction gives
no guarantee that the marker will never appear again at the station.
The later moving reads eventually reach blank input, and the full
replays ask the same question. A computation that changes its own
table and autonomously formulates the next query remains open.

## Verification

```sh
lake build Rule30.QuickLibraryLookup
python3 -m unittest discover -s tests -p test_quick_library_lookup.py
```

The [tests](../../../tests/python/quick_library/test_quick_library_lookup.py) include arbitrary
extensions of each local crossing and direct evolution of complete
finite inputs, including all one-record queries and tables.
The unbounded statements follow from the Lean proofs.
