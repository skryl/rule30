# A physical return for cyclic tag (01, 1, 10)

The same Rule 30 orbit reads a block, displays its append, and reads that
append after an arbitrarily long full pass. This repeats forever. A single
cell change **at the displayed append** reverses its later read without
disturbing any intervening head or append.

The source language matters. Put `B(a) = a 1 (1−a)`, so the two blocks
are `011` and `110`. Reading `011` deletes three bits and appends `1`
then `10`. Reading `110` appends `01` then `1`. The source cursor returns
to zero each time. Thus a block is replaced by its opposite, behind the
entire remaining queue. `Queue.triple`, `Queue.partialPass` and `Queue.full`
prove this with the actual `CTS.next` on the three appendants.

## Initial data and observations

Let `v` be an arbitrary binary mask, `n = |v| + 2`. The stationary live
cells hold `(b,a)` at sites `(10,6)`. Read the following letters as blocks.

```
a   (v[0] XOR b)   ...   (v[|v|−1] XOR b)   b
```

This covers every sequence of at least two blocks. The same west works for
all four pairs at fixed `v`. Sites 11 and above are arbitrary. On each
visit `j ≥ 0`, put `t = 13065 j`.

| Tick | Sites in read order | Physical content |
|---|---|---|
| t | 10, 6 | Both live bits on the Trio station |
| t + 148 | −63, −66, −65 | Current three source bits |
| t + 164 | −73, −72, −71 | Appended three bits |
| t + 182 | from −85 | Holly departure packet |
| t + 13054 | from 10 | Holly arrival packet |
| t + 13065 | 10, 6 | Next pair on the original station |

For each visit, `Queue.every` gives a word `s` such that the source at
step `3j` is `seen[j] ++ s`, and at step `3j+3` is `s ++ sent[j]`. It
also proves `seen[j+n] = sent[j]` for every `j`. The block readings are
literal cells with no computed decoder. This accounts for all individual
source operations but displays the combined append once per three
operations.

## Wiring

[Twin](../scan_twin/README.md) moves both live bits into a five-state packet.
Ten fixed commands compute a pair map. Its four outputs select five-state
indices `3,4,1,0`, in pair order `00,01,10,11`. The same 16-tick command
as [Trip](../scan_trip/README.md) exposes the two append words. Additional
cells distinguish the carried second bit. The west behind that command
is prepared for the return flight. This version uses the Trip outlet
itself and does not run a Canal alarm.

| Returned pair | Five-state packet integer | Output (integer, width) | Holly departure → arrival |
|---|---|---|---|
| 00 | 50 | 126, 7 | 7 → 5 |
| 01 | 178 | 62, 8 | 4 → 7 |
| 10 | 238 | 75, 8 | 5 → 3 |
| 11 | 78 | 163, 8 | 8 → 4 |

Integers put the low bit on the west. An 18-tick command with width 30
and value 986533194 feeds the four packets to a common
[Holly Nine](../../hidden_tile/holly_nine/README.md) flight, depth 1096. The landing
at offset +95 uses an 11-tick command with width 21 and value 239320.
`Dual.returns` returns both bits and restores the entire designated
western continuation. The construction works for every map of two
bits to two bits.

The controls for this queue use only adjacent taps in `v`, with a zero
after the last tap. For incoming `(x,y)` the next pair depends on position
`i = j mod n`.

```
i = 0    (NOT y, x)
i = 1    (NOT (v[0] XOR y), x)
i ≥ 2    (x XOR v[i−2] XOR v[i−1], y)
```

Each full pass complements both live bits. The position sequence is
installed once. No run-time controller supplies taps or computes future
source states. `Queue.western` proves the common western row is ultimately
periodic. `Queue.limited` also permits a finite replay of any `k` visits
with only `13065 k` western cells and the 11-cell station.

There is a separate three-way return. `Shuttle.again` applies any `k`
Twin maps before the original Trip outlet, returns its `011,110,000`
signals as pairs `00,01,11`, and takes `12983 + 907 k` ticks. The quiet
signal merges `10` and `11`. Both types of return can share one schedule
by `Shuttle.continuous`.

## Intervening on a generated append

Set `b = 0`. At tick 164 the generated append is `B(!a)`. Exchanging its
two end bits writes `B(a)`. Changing just site −73 instead is a separate
one-cell diagnostic. That gives `010` or `111` on the edited row and
the same returned pair as exchanging both endpoints. `Dual.assign` and
`Queue.switched` prove the later reads and appends match an ordinary
orbit with opposite initial head, starting at the next visit. In
particular, `Queue.delayed` proves exact agreement with the original
on visits 1 through `n−1`, then an opposite head at `13065 n + 148`.
The ordinary orbit requires no edits.

For instance, mask `11` and initial pair `00` start with
`011 110 110 011`. The first output `110` passes behind three blocks.
At tick 52408 the ordinary orbit reads `110` and either diagnostic reads
`011`. The raw replay checks every command through the pair map, the
outlet, first low on the moving flight, receiver message, landing, and
each stationary return against one Rule 30 evolution.

```sh
lake build Rule30.CyclicScanShuttlePatch
python3 -m research cyclic_scan_shuttle 11 00 --visits 5
python3 -m research cyclic_scan_shuttle 11 00 --visits 5 --edit cell
python3 -m research cyclic_scan_shuttle 11 00 --visits 5 --edit block
python3 -m unittest discover -s tests -p test_cyclic_scan_shuttle.py -v
```

Long replay tests use `orbit_fast` and `preload_fast`. The scalar
tests enumerate every suffix in the outlet and relaunch light cones.

## Scope

There are only two independently writable live bits. All other source
letters are represented relative to a shared polarity by a read-only
mask. The one-cell diagnostic establishes independent delayed reuse
for the first payload. It does not give a separately writable cell per
block. This family is productive and periodic, has no halting case and
does not prove a universal cyclic-tag simulation.
