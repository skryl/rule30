# A read-only Queue observer using four returns and an echo

The [original Queue encoding](../overview/README.md) works with an observer
that reads pairs of cells, compares the positions of heads and copies
a delay by walking two heads in tandem. It needs no tap calibration,
tape length, queue contents, numerical rank or saved band of bits.
The program still comes from the moving header. All the heads read
one unmodified Rule 30 space-time diagram.

For fixed table dimensions the control is finite. The observer has
**unbounded head positions** and can revisit earlier times. In
particular, it can keep a survivor row bookmarked while looking
ahead to the end of the tape. This extra information matters. These
results establish a read-only observation protocol. The observer
is external, and the proof does not give a local halting pattern
or establish weak universality.

## Four returns

A strobe is P ticks, where P = 16 times 2 to the power max(1,d)
for header length d. At tick t a head starts at physical site t−3.
Compare two rows by scanning the heads left together. Stop as soon
as either sees a 1. The second row wins only if the first head sees
1 and the second sees 0. A tie loses.

Keep the launch as the reference. Visit successive strobes until
four rows have won against this same reference. Label them A, B, C
and D in encounter order. Compare the saved row positions by the
same paired scan.

| Outcome | Head symbol | Survivor launch |
|---|---|---|
| A wins against B | 1 | A |
| Otherwise B wins against D | 0 | B |
| Neither | Empty | None |

C counts as a return. Its distance never needs to be compared with
the other three. A nonempty winner is already the row for the
surviving queue. In the zero case move there immediately. In the
one case read the current slot from the program. Its bounded value
m specifies how many echoes to use. Zero echoes leave the cursor
at A.

### Why these comparisons work

Write J = 2^j and R = J(B(w)+1) for the current launch in the
Queue proof. These variables are absent from the interpreter.
On every strobe the nearest 1 below ray −2 is farther left precisely
when the stream index has more trailing binary zeros. Since R/J is
odd, the four winners against the reference occur after J, 3J, 5J
and 7J strobes. The index R/J modulo 8 is 7 for head 1, 5 for head 0
and 1 for empty.

| Tape | Extra trailing zeros at A | B | C | D |
|---|---|---|---|---|
| Head 1 | 3 | 1 | 2 | 1 |
| Head 0 | 1 | 3 | 1 | 2 |
| Empty | 1 | 2 | 1 | 3 |

The winning value is exactly three because each pop leaves an odd
factor at the next symbol address. The scans use only relative order.

## Copy the end interval

Keep the first survivor bookmarked. On a separate cursor repeat
the four-return procedure, always moving to the next survivor,
until the first empty observation. This is an inner search and
cannot announce a halt. Keep A and B from this empty observation.

Start one head at this A and another at the original survivor.
Advance both one strobe at a time until the first reaches B. Keep
the second head where it is. For each further copy restart only
the first head at A. After m copies, the second is at the exact
launch of the surviving queue with the appendant added. Advance
the slot cyclically and repeat the main procedure from this launch.

In the proof the empty launch has stream index K = 2^k. Its A
and B have indices 2K and 4K. Each copy advances the survivor by
2K. The header entry m is B(v)/2 for the required appendant v.
Consequently the total advance is K B(v), independent of the bits
in the surviving queue. Equality of positions stops each copy,
so the interpreter never calculates K or subtracts two timestamps.

## What the heads store

A row bookmark is a read-only head on the ray starting at site −3.
To inspect the bookmarked time, a scanning head can move to it on
that ray, read left, then return right until it meets the bookmark.
Placing another head at a bookmark can use a fixed home position
and forward strobe steps. The procedure reuses a fixed number of
heads. The inner search replaces its own four contacts on each
iteration and keeps just the survivor for the main operation.
The table width bounds the copy counter and the number of slots
bounds the phase. Only operations and control have fixed bounds.
The heads may travel arbitrarily far.

[The Lean model](../../../Rule30/CompassQueueEchoRun.lean) uses natural numbers
for row positions. It verifies the paired scans, first returns,
tandem walks and the resulting observation relation. It does not
compile these primitives into a specific machine model of mobile
heads. The [Python replay](compass_queue_echo.py) uses a cached diagram
for random access to individual cells and keeps a separate validation
log. Every queried cell is checked by an independent Rule 30 replay.

## Example

Run these commands from the repository root.

```sh
make orbit_fast
python3 -m research compass_queue_echo --rules '1,0' --word 1 --steps 4
python3 -m research compass_queue_echo --rules '0,' --word 10 --steps 2
python3 -m unittest discover -s tests -p 'test_compass_queue_echo.py'
```

The first example has P = 256. Its first main reading finds A at
tick 256. The inner search takes its two bookmarks at ticks 2,304
and 6,400. Three copies carry the survivor to tick 12,544. All times
in the table are physical ticks from the initial patch.

| Launch | Slot | Head | Copies | Next launch |
|---|---|---|---|---|
| 0 | 0 | 1 | 3 | 12,544 |
| 12,544 | 1 | 1 | 2 | 80,128 |
| 80,128 | 0 | 0 | 0 | 129,280 |
| 129,280 | 1 | Empty | 0 | Stop |

The last empty observation uses D at tick 1,046,784. The first
three launch times above are also the original Queue return times.
The different observations need not finish at the same tick.

## Verification

Import `Rule30.CompassQueueEchoRun`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Echo`.

| Source | Theorems |
|---|---|
| [Gap](../../../Rule30/CompassQueueEchoGap.lean) | `Scan.unique`, `order`, `Launch.scan` |
| [Stamps](../../../Rule30/CompassQueueEchoStamps.lean) | `Contacts.unique`, `Launch.contacts` |
| [Read](../../../Rule30/CompassQueueEchoRead.lean) | `Read.unique`, `Launch.exact`, `Launch.survivor` |
| [Tail](../../../Rule30/CompassQueueEchoTail.lean) | `Launch.endpoints`, `Launch.separation`, `Walk.run`, `Copies.exact` |
| [Step](../../../Rule30/CompassQueueEchoStep.lean) | `Launch.route`, `Launch.bounded`, `Launch.command`, `Launch.advance` |
| [Run](../../../Rule30/CompassQueueEchoRun.lean) | `Track.advance`, `header`, `correct`, `marked`, `empty` |

The `marked` theorem accepts every `Plan.Target` and binary input.
It checks the current slot and head 1 before the step, including
when the slot appends nothing. The `empty` theorem handles ordinary
empty-tape halting for every finite cyclic tag program.
