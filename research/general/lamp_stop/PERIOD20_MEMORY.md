# A delayed read and two self-restoring Rule 30 programs

Two initial cells select the stored bit and the trigger. A third cell
holds a writable target. In the short layout the program flips the
stored bit and reads the changed value on its next pass. In the long
layout it preserves the stored bit, which decides whether to flip the
target. Each layout repeats forever with an exact local visit signal.

All positions use the same moving coordinate. At tick $t$, read position
$j$ at physical cell $j+t$. Every bit is installed at tick zero.
The line evolves by ordinary Rule 30 without interventions.

## Installation

Choose a delay index $k\geq0$, a logical bit $b$, an enable $g$ and
a target $y$. From site 18 eastward, concatenate these blocks in order.

| First site | Initial data |
| --- | --- |
| 18 | $y$ |
| 19 | $1-b$ |
| 20 | `0110001` |
| 27 | $4k$ copies of `01110` |
| $27+20k$ | `01` |
| $29+20k$ | $1-g$ |
| $30+20k$ | `10011` repeated forever |

All cells farther west are free. For fixed periodic backgrounds put a
one on every even site west of 18 and a zero on every odd site there.
The eastern phase is fixed because each increment of $k$ adds twenty
cells. [Literal pins](../../../Rule30/Period20MemoryPins.lean) proves
that switching either input changes exactly one initial cell.

## A first response at arbitrary distance

Inspect sites 19 through 25 every tick. With $g=0$ none of the four
words below ever appears there. With $g=1$ the first match is exactly at
$15k+5$. Its index is $(2b+3k)\bmod 4$.

| Index | Word in increasing site order |
| --- | --- |
| 0 | `0110011` |
| 1 | `0011001` |
| 2 | `1110011` |
| 3 | `1011001` |

[The delay proof](../../../Rule30/Period20MemoryDelay.lean) moves the
front twenty positions west in fifteen ticks and controls all earlier
ticks. [The first-response theorem](../../../Rule30/Period20MemorySignal.lean)
uses a [finite read table](../../../Rule30/Period20MemoryRead.lean)
at contact. The proof works for every $k$. Further matches are possible.

[The gate](../../../Rule30/Period20MemoryGate.lean) uses $k=4n+3a$
for another bit $a$. At tick $15k+6$, cells 19, 20 and 21 contain
$\neg b$, $a$ and $g\land\neg a$. The next Rule 30 update puts
$\neg b\mathbin{\mathrm{XOR}}(a\lor g)$ at 19.

There is also a [shielded initialization](../../../Rule30/Period20Memory.lean)
using two phases of a 40-tick moving cycle. The eastern reader still
works. With the trigger disabled the two phases agree forever on the
entire half-line $j\leq-202$. With it enabled they agree there through
tick $15k$. The shield supplies its own western data.

## Restored programs with exact signals

Now fix $k=0$ or $k=1$. At times $0,P,2P,\ldots$, the line from 18
eastward again has the installed form. All cells from 20 onward,
including the trigger, return to their initial values. At each step
between visits use the **current** $b,y$ in this table.

| $k$ | $P$ | New $b$ | New $y$ | Marker from site 21 | Tick within visit |
| --- | ---: | --- | --- | --- | ---: |
| 0 | 160 | $b\oplus g$ | $y\oplus g$ | `1001111` | 5 |
| 1 | 2,560 | $b$ | $y\oplus(g\land\neg b)$ | `11001001010` | 20 |

The marker appears **if and only if** $g=1$ and the tick modulo $P$
equals the last column. No external clock is needed to recognize a
visit. On the short program, the cell at 19 when the marker appears
equals the current logical $b$. With the trigger enabled it alternates
on successive visits.

* [Boundary evolution](../../../Rule30/Period20MemoryWind.lean)
  derives each incoming bit from the periodic exterior. The
  [finite table](../../../Rule30/Period20MemoryTable.lean) checks the
  return of all 16 combinations of length, store, trigger and target
  in the Lean kernel.
* [Iteration](../../../Rule30/Period20MemoryReturn.lean) proves the
  invariant at every visit of the same orbit. The arbitrary western
  cells may also evolve.
* [The marker scan](../../../Rule30/Period20MemoryMark.lean) checks
  every intermediate tick. [The all-time equivalence](../../../Rule30/Period20MemoryBeacon.lean)
  transfers it to both stored values and every western payload.

The delay is unbounded across installations. The two restored programs
have fixed finite state on the inspected patch. These markers report
visits. A general halt detector would also have to certify that the
simulated program halts exactly when the detector fires.

## A counter drives a NAND operation

Use the long program with the trigger on and a one at site 19
($b=0$). Its current count is $2z+y$, using sites 17 and 18. Leave
a separate target $s$ at 16. On every visit the following events occur.

| Offset | Physical result relative to the start of the visit |
| ---: | --- |
| 20 | The marker appears. Sites 17 and 18 still show $z,y$. Site 16 holds $s\oplus\neg(z\oplus y)$. |
| 21 | Site 16 holds $s\oplus\neg(z\land y)$. |
| 2,560 | The next visit starts with count $(2z+y-1)\bmod4$. |

The [decrement proof](../../../Rule30/Period20MemoryRipple.lean)
and [repeated NAND](../../../Rule30/Period20MemoryNand.lean) use the
evolving target at the beginning of each visit. At the marker, site
16 keeps its value over the next tick exactly when the count is zero.
The [zero test](../../../Rule30/Period20MemoryZero.lean) gives both
directions for every tick of the original run.

The [payload invariant](../../../Rule30/Period20MemoryPayload.lean)
also gives the exact update of any finite number of adjacent western
bits at every return. It makes no assumption that those bits are reset.

[The western bank](PERIOD20_BANK.md) couples this counter to an
unbounded register on one orbit. The two count bits also select a
travelling pulse that interacts with every register digit.

## Independent replay

~~~sh
make orbit_fast
python3 -m research period20_memory 0 --visits 4
python3 -m research period20_memory 1 --visits 2
RULE30_PERIOD20_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_period20_memory
lake build Rule30.Period20MemoryBeacon
~~~

The [encoder](period20_memory.py) requests physical windows from the
ordinary light-cone runner. The tests compare whole patches and all
marker times, with both initial target values. The wide check samples
every tick through 122,900 in the four enabled and disabled cases for
$k=8193$. It is a finite cross-check of the first-response theorem.
