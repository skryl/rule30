# Recognizing a Bell command from one row

For every marked cyclic tag program and finite tape the **same predicate
on a single ordinary Rule 30 row** detects exactly the marked commands.
It works at every tick, with no recurrence for the next release, supplied
program, instruction count or earlier readings. The installed patch and
periodic tails are exactly those of [Bell](../../compass_bell/overview/README.md).

The predicate measures **both absolute edge positions** and checks a
candidate history encoded in their distances. This unbounded external
comparison carries a substantial part of the computation. The result
does not give a fixed local detector or Rule 30 universality. In
particular the same orbit has high gate bits that the comparison
rejects. Every installed input still has the same freely located
finite word language.

**How much does the reader do?** In a [control experiment](../seal_control/README.md)
it reports exactly the same commands at exactly the same ticks on a
solid block expanding over a stationary stripe. The measurements supply
the initial data and a clock. The reader validates the computation.

## What the reader sees

Let L be the leftmost one and R the last site whose cell disagrees
with the cell 143 sites farther right. Let s be the initial Bell index.
At physical tick t the edge laws give

```
L = -64s - 2 - t        R = 6 + t
4 - L - R = 64s        R - L - 8 = 64s + 2t
```

Recover s from the first difference. Require the second difference to
be 2 modulo 64. Its quotient e on division by 64 is the current strobe
index just before the gate update. Decode the initial program p and
initial tape w from s. At e, Bell's ordinary tape field gives a candidate
remaining tape v. Its six-bit alignment count j specifies how many
bits to take from the terminal payload as a candidate consumed prefix
u. Repack the candidate, requiring exact equality to e, with

```
e = Bell.launch(p, Bell.number(u ++ Bell.format(p)), length(u), v)
```

Here ++ denotes concatenation. At the first command u is empty and
this is precisely Bell's original installation. At later commands the
extra history bits change which dates are recognized.

## The comparison

On the single stream D = u ++ v start two read positions at zero.

1. Advance the fast position over w, requiring equal bits.
2. For each bit of u at the slow position, reject if the positions
   coincide before the read. Advance the slow position by one. For
   a one, advance the fast position over the current appendant,
   requiring equal bits. Advance the cyclic phase on either input.
3. Require the fast position to end exactly at the end of D.

The positions only move forward. After the initial check the
intervening stream is the current queue. Equality of positions would
allow a read from an empty queue. For example an empty input and
single rule 11 would otherwise admit u = 1 and v = 1, since
11 equals the proposed output. The comparison requires no constructed
queue and no replay of earlier Rule 30 rows.

Finally test the **one raw bit at R + 3**. The Rule 30 update producing
it computes the mark from Bell's gate inputs. A row with a failed
comparison always gives a negative answer.

The [main theorem](../../../Rule30/CompassSealAlarm.lean) proves the equivalence
at every tick and over all time. [Order](../../../Rule30/CompassSealOrder.lean)
proves strict chronology and that no accepted date intervenes between
successive commands. A final empty queue has one last accepted row and
no mark. [Bounds](../../../Rule30/CompassSealBounds.lean) gives the finite
window from −B through B+143 for any B enclosing both edges. For
example B = 64s+6+t suffices. This bound is extra information for a
finite measurement and grows without limit. The abstract row predicate
uses the two edge definitions directly.

## Two high bits on the same run

Take the four rules 1, empty, empty, empty. Start with 1 and mark
phase 1, counting from zero. The first command writes a new one.

| Tick | Raw bit | Accepted | Meaning |
| ---: | ---: | --- | --- |
| 1 | 0 | yes | The original one |
| 232,138,298,145 | 1 | no | Bell's old date with a static payload |
| 467,966,448,417 | 1 | yes | First accepted high, reading the written one |

[Example](../../../Rule30/CompassSealExample.lean) proves these distinctions.
The small full replay below samples real windows on the packed empty
input for a one-rule program with empty appendant, including a high
at tick 97 which the test rejects. The four-rule replay uses the
proved edge laws and 26-tick upper-ray period. It only simulates the
short representative light cones.

```sh
lake build Rule30.CompassSealExample
python3 -m unittest discover -s tests -p 'test_compass_seal.py'
python3 -m research compass_seal --full --backend avx512
python3 -m research compass_seal --rules 1,,, --mark 1 --word 1 1 232138298145 467966448417
```
