# Three independent inputs with a repeating controlled XOR

One KEEP instruction now preserves three bits through a two-pass
cycle. Each single pass flips the first bit and uses the second to
decide whether to flip the third. Three simultaneous Rule 30 sites
suffice to recover all eight states. A common read can transfer the
first bit and a Boolean result into the [Duo queue](../march_duo/README.md).

## Loading and reading

Place a, b and c at sites 26, 29 and 32 of the 50-cell word
`0xdfe92dd284a`, low bit west. The other cells stay the same
across all eight inputs. Use the repeating KEEP field to the west
and zeros from site 50 on. The [western field](../../../Rule30/MovingReelMarchTripleLine.lean)
is eventually periodic and independent of the three bits.

Five KEEP passes load the first record. Each pass takes 26 ticks
and moves the origin 13 sites west. At tick 130 the stored word
starts at site −65. Each subsequent KEEP applies the update

```text
(a, b, c)  →  (NOT a, b, c XOR b)
```

The eight [checked 50-cell records](../../../Rule30/MovingReelMarchTriple.lean)
share their western 26 cells. The proof allows arbitrary cells east
of each stored record. Two passes return the original record.

At tick 140+26i read the three sites below. The values in the
table describe the logical state at the start of that pass.

| Site | Value |
| --- | --- |
| −42−13i | a |
| −24−13i | s = a XOR b XOR c |
| −23−13i | q = b if a is one, c otherwise |

To recover the other operand, take s XOR a XOR q. The first site
tells which operand appears at the third site. The [read theorem](../../../Rule30/MovingReelMarchTripleRead.lean)
identifies all three values in ordinary Rule 30 evolution.

The [recurrence](../../../Rule30/MovingReelMarchTripleCycle.lean)
between consecutive three-site readings is itself reversible and
nonlinear. If the readings are a,s,q, the next ones are

```text
NOT a
NOT (q XOR (s AND a))
s XOR a XOR q XOR (a AND q)
```

This permutation has order two. These are equations on sites of
the same orbit. They do not assert that changing a single site of
a redundant 50-cell record implements that logical edit.

## Transfer to two-place storage

Choose a nonnegative number m of complete waiting cycles in the
initial western field. All three operands remain available until
the [common read](../../../Rule30/MovingReelMarchTripleRelease.lean).
After the last wait an 18-tick scan and three KEEP passes give

```text
[a XOR NOR(b,c), a]
```

The pair is ready for any subsequent Duo program at tick 226+52m,
site −94−26m. This transfer discards the distinction between the
three values of b,c with NOR zero. An XOR instruction on the two
released operands gives the new pair [a, NOR(b,c)]. That pair
survives the [entire Duo storage and return](../../../Rule30/MovingReelMarchTripleGate.lean)
with any further wait count d. The full transfer takes 634+52(m+d)
ticks and moves 279+26(m+d) cells west. The finite construction
uses the same period-143 west and blank east for all m,d and
all eight initial triples.

The repeating operation can retain data through arbitrarily many
updates and the release can feed later physical gates. The release
time is still programmed at startup. A renewable source of a third
independent operand and an unbounded store remain open.

## Replay

```sh
python3 -m research moving_reel_march_triple 010 4
python3 -m research moving_reel_march_triple 100 2 --release 3 --full
python3 -m unittest discover -s tests -p 'test_moving_reel_march_triple.py'
```

The [replay](moving_reel_march_triple.py) checks all three read
sites, the 50-cell records, control traces and queue handoff on raw
orbits. The [tests](../../../tests/python/moving_reel/test_moving_reel_march_triple.py) include
all eight initial triples. The first example observes the repeating
field. The second uses the full finite patch and returns the pair 11.
