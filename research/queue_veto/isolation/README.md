# How much else must change with the warning cell?

At a fixed Canal receiver, a [diagnostic edit](../gate/README.md)
can cancel an imminent signal forever. Can two ordinary runs arrive at
the warning with only that cell different? After a short quiet interval,
the answer is **no**. In fact, matching thirteen surrounding cells
forces the second receiver to signal too.

Take two receivers with the standard medium extending west, arbitrary
initial phases and unrestricted eastern halves. Their positions and
elapsed times may differ.

* Receiver A first reads `01` at time t + 8, with t ≥ 19.
* Receiver B has stayed quiet before time s and is then in phase 3.
* Compare the two rows at t and s. The following sites agree.

```text
east of receiver   1  2  3  4  5  6  7  8  9 10 11 12 13 14
required           =  =  =  =  ·  =  =  =  =  =  =  =  =  =
```

For **s ≥ 3**, B first reads `01` at s + 8. For **s ≥ 6**, site 5
also agrees and is high. Thus a late transmitter using site 5 to
select silence must change at least one other cell in this strip,
or depart from these timing and medium assumptions.

## Sharp examples

Each row gives two ordinary zero-tailed starts with phase `3−t` and
`3−s` modulo 13. The hexadecimal numbers start just east of each
receiver, low bit first. Site 5 differs in every example. The other
sites agree up to the stated width.

| Width | t | s | A | B | First at A | First at B |
|---:|---:|---:|---|---|---:|---:|
| 13 | 19 | 19 | `0x17526e4` | `0x1201b084` | 27 | Never |
| 14 | 18 | 18 | `0x60de` | `0x64ccc92` | 26 | 39 |
| 14 | 19 | 2 | `0x70b9fcc` | `0x1a` | 27 | Never |
| 14 | 19 | 5 | `0x817b84` | `0xb4b2` | 27 | 13 |

A [finite ancestry check](../../../Rule30/QueueVetoIsolationTable.lean)
excludes incompatible prefixes in either history. The
[comparison proof](../../../Rule30/QueueVetoIsolation.lean) uses the remaining
cases to force the signal. The [examples](../../../Rule30/QueueVetoIsolationSharp.lean)
include closed quiet states for both infinite silence claims.

```sh
lake build Rule30.QueueVetoIsolationSharp
python3 -m unittest discover -s tests -p test_queue_veto_isolation.py
```
