# A generated count indexes a table

One uninterrupted Rule 30 run executes a [signed program](MAJORITY_SIGNED.md)
from zero. Its computed count N selects the record at
**i = floor(N/2)** in a two-column table. Two separate physical bits
D[i] and E[i] supply that record. The first marked visit produces D[i],
the OR of D[i] and E[i], and then the carry from incrementing the OR.

A single-cell test checks that the generated value matters.
Replace just the first result with z on the row where it appears.
The next OR becomes z OR E[i] and the later carry changes accordingly.
The ordinary run uses no edits.

## Replay

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_lookup AOOO 1000 01011 11100 --flip
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority*.py'
```

The program produces 1, 3, 5 and 7. The selected index is 3. With
D[3] = 1 and E[3] = 0 the ordinary run gets 1, then 1, then a carry.
The second run flips one cell after reading the first result.

| Observation | Tick | Site | Ordinary | Diagnostic |
|---|---:|---:|---:|---:|
| Selected D bit before the edit | 2925 | 582 | 1 | 1 |
| OR with E | 3093 | 504 | 1 | 0 |
| Incremented number is positive | 3261 | 426 | 1 | 1 |
| Incremented number is below two | 3265 | 430 | 0 | 1 |

The last bit is the complement of the carry. The measured carry is
therefore 1 in the ordinary run and 0 in the diagnostic.
The diagnostic uses the original selection coordinates because the
one-cell change can also affect the local confirmation of the read.

## How selection works

A table of m rows adds 4m commands. In every record W writes D into
the low digit, V takes its OR with E, A adds one and S subtracts one.
The last two commands both use a fixed high pin. They expose the
arithmetic consequence and preserve the higher count for the next
table position. The **only input-dependent sites** are one pin per
address instruction and one per column in each record.

Denote the length of the address program by L. The whole circuit fits
in 73 + 246(L + 4m) cells with blank exteriors. At record j the first
sample is at

```
t = 33 + 168(L + 4j + 1) + 12j
x = 78(4m − 4j − 1) + 12j.
```

The first cell of a sample is read at (t,x), the second at
(t+4,x+4). For V shift both by (+168,−78), and for A by (+336,−156).
At every earlier record all three pairs are (1,0), regardless of
the table's contents. The selected record has the following pairs,
where B = D[i] OR E[i].

| Command | First cell | Second cell |
|---|---:|---:|
| W | D[i] | 1 |
| V | B | 1 |
| A | 1 | 1 − B |

Each record boundary retains the quotient of N by two. The j-th probe
is delayed by j full twelve-tick pulses. The leftover count before
writing is i−j, so for j < i the probe still sees a clock. At j = i
the marker reaches the gate at that probe. The decoder checks this
first mark without knowing N or precomputing any selected payload.

## Scope and proofs

The program must be legal and the generated index must fit in the
table. The probe site moves between records. The first marked value
feeds two more physical operations. The current design does not
route it to a common outgoing port with its full address intact.
The marker can pass through other records at other times. There is
no claim that later probes are silent or that the machine is universal.

All results use `Rule30.Grid.Revisit.Majority.Signed.Lookup`.
[Gate](../../../Rule30/GridRevisitMajorityLookupGate.lean) checks W and V.
[Plan](../../../Rule30/GridRevisitMajorityLookupPlan.lean) proves the
arithmetic invariant and [Pins](../../../Rule30/GridRevisitMajorityLookupPins.lean)
checks the physical wiring. [Row](../../../Rule30/GridRevisitMajorityLookupRow.lean)
gives `earlier` and `selected`.
The [extended marker](../../../Rule30/GridRevisitMajorityLookupEdge.lean),
[contact](../../../Rule30/GridRevisitMajorityLookupContact.lean),
[delivery](../../../Rule30/GridRevisitMajorityLookupInject.lean) and
[trial](../../../Rule30/GridRevisitMajorityLookupTrial.lean) lead to
[control](../../../Rule30/GridRevisitMajorityLookupControl.lean), the ordinary
row theorem for forcing either value at the generated site.

The [stationary version](MAJORITY_STATION.md) uses a population of
raw input bits as the address and makes every first read at site 0.
