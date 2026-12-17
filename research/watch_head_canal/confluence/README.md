# Confluence · a physical gate for two regenerated Queue bits

A fixed station sees the same 30-cell stamp **exactly once** in all
four ordinary runs and all 28 diagnostic runs. The adjacent cell
computes the NOR of the two regenerated contacts. One tick later
its western neighbor carries OR.

## Ordinary runs

Start with [Dyad](../dyad/README.md) and set the ten sites
32 through 41 to the low-bit-first representation of 153. As before,
the only input switches are sites 95 and 92. The same Queue program
`(01,10)` consumes two independently chosen one-hot records. After
four tag commands the records are complemented. Their leading rails
are two literal Rule 30 cells, A and B.

| Input | A and B | Tick of joint read | Sites A and B | Output at 1149 | Next cell at 1148 |
| --- | --- | --- | --- | --- | --- |
| 00 | 11 | 1330 | 1416, 1412 | 0 | 1 |
| 01 | 10 | 1602 | 1689, 1686 | 0 | 1 |
| 10 | 01 | 1398 | 1485, 1481 | 0 | 1 |
| 11 | 00 | 1670 | 1757, 1754 | 1 | 0 |

Watch sites 1119 through 1148 for `101101110011001010010110101010`.
At its unique appearance, site 1149 gives the result. Appending
`1` to the stamp makes an always-on AND detector on the original
inputs. Appending `0` gives NAND. The unique occurrence is at tick
12279 for every input. Neither detector needs a clock, a moving
address or a search for an intermediate tag command.

## Why both records matter

Test three switches on fresh copies of the orbit. Switch u inverts
the first record's generated contact on rail 5 after two commands.
Switches v and w independently invert the two later contacts in the
table. The 32 resulting histories include the four ordinary orbits
with all switches off. The altered histories are interventions.

With input bits a and b the two later cells obey

```
A = (!a XOR u) XOR v
B = (!b AND !(a AND u)) XOR w
```

For each a, b and u, all four assignments of the two later cells can
be selected. In every history the output bit is `!(A OR B)`. Thus
the same physical detector reads the actual regenerated contacts
even when their values disagree with the expected source tape.

For input 10, flipping only the earlier low at tick 334, site 421
changes the later pair from 01 to 10. In particular **the second
record changes**. On that altered run, lowering the later first
contact at tick 1398, site 1485 gives 00 and produces the positive
report. Restoring the second high at site 1481 suppresses it.

## Verification and limits

[Result](../../../Rule30/WatchHeadCanalConfluenceResult.lean) proves the
two fixed detectors, the 32-history truth table and the one-step
westbound transmission. The kernel checks a packed simulation up to
tick 12748. A steering invariant excludes the stamp after that.
The separate runner also checks all occurrences of a second stamp
at the western neighbor. Lean only needs the first stamp and the
one-step local Rule 30 equation to establish the transmitted value.

This gate has a fixed finite input range. Composing it indefinitely
or feeding it from a general halt event remains open. The generic
tag interpretation still uses the calibrated reader.

```sh
make orbit_fast
python -m research watch_head_canal_confluence
python -m unittest discover -s tests -p test_watch_head_canal_confluence.py
lake build Rule30.WatchHeadCanalConfluenceResult
```
