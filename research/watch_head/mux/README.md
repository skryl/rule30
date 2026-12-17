# A conditional write feeds the next address every 16 ticks

Rule 30 takes a pair of independent bits A, B and an address p. It
complements the addressed bit, keeps its neighbor, and sends the **new
value of the addressed bit** to choose the next write. At the read the
three cells are consecutive. One fixed five-cell pattern suffices to
read them, whatever lies to either side.

This repeats every 16 ordinary ticks on an unbounded sequence of
pairs. The input specifies the first address and any finite list of
pairs. The same two backgrounds work for all inputs. On the same
orbit, arbitrarily long prefixes also return for further passes while
the first pass is writing fresh pairs.

The advancing reader carries one address bit. Once the finite list
ends the pair is always 01. The returning passes reproduce their old
choices. This gives no way yet to feed a newly rewritten, arbitrarily
deep record back into a later pass for a different computation.

## Run the example

```sh
make orbit_fast
python3 -m research watch_head_mux 0 11 01
python3 -m research watch_head_mux 0 11 01 --flip 0 A
python3 -m unittest discover -s tests -p test_watch_head_mux.py
```

The ordinary run starts with these observations. A comes first in
the pair notation. In the physical row B is to the left.

| Tick | Address | Original AB | Written AB | Sent | Destination of next write |
| ---: | ---: | --- | --- | ---: | --- |
| 12 | 0 | 11 | 01 | 0 | A |
| 28 | 0 | 01 | 11 | 1 | B |
| 44 | 1 | 01 | 00 | 0 | A |
| 60 | 0 | 01 | 11 | 1 | B |

The second command is a diagnostic edit. It changes just the A cell
after the first write, site −5 at tick 12. The next write now changes
B. Changing B alone at the first write leaves the next destination
unchanged. Changing the middle address alone selects the other cell
for reading. With `--flip 0 early` the address changes one tick earlier,
so it selects the other destination for the **first** write.

## Follow the physical cells

For pair i set j = −8i. A ray r occupies site r+t at tick t. Each
launch uses the next 24 rays to the left. At tick 16i the incoming
address sits at j+1, just to the right of a zero at j.

| Tick after launch | Site or sites | Value |
| ---: | --- | --- |
| 0 | j−19, j−17 | B, A |
| 9 | j−10, j−8 | B, A |
| 11 | j−8, j−6, j−4 | B, p, NOT A |
| 12 | j−12 through j−5 | `10001` B′ p A′ |
| 16 | j−8, j−7 | 0, next address |

A′ = A XOR (NOT p). B′ = B XOR p. The next address is A′ if p = 0
and B′ if p = 1. The stated data values at ticks 0, 9 and 12 occur on
the same two rays. Intermediate values can change.

The low five cells at tick 12 shield the entire unread half-line
during the next four ticks. Raw A′, B′ and p can therefore vary
independently at that instant. Every replacement gives the
corresponding address and exactly the same unread tape at tick 16.
These comparisons isolate the causal inputs. No replacements are
needed to operate the unedited machine.

Two different outgoing addresses continue to give different writes
at the next pair. Each intervening 01 or 10 carries the difference
onward. A 00 or 11 gives equal outgoing addresses again. This is
an exact criterion at every later pair, including the infinite
continuation.

## Preparing arbitrary data

At each launch the 24 cells starting at j−24 hold the command, least
significant bit first. For an explicit pair the word starts at
`0xe4911b`. XOR in `0x2eb0c2` for A = 1 and `0x20` for B = 1.
The masks are disjoint. The infinite supply uses a second spelling
`0x2b6f76` of 01.

The [encoder](watch_head_mux.py) works backwards once, before launch.
For each pair it adds the command and inverts 16 ticks on the desired
remaining tape, solving for cells from right to left. The command
protects the unread half-line from all cells to its right, including
the address. The encoder never needs to calculate future choices.

The infinite 01 supply satisfies the 16-tick return with a 24-ray
shift. Its left background has period 1,784. The Lean proof checks
a finite interval and uses periodicity beyond it. A second finite
check proves that inverting one command extends the portion that
can differ from this background by at most 1,784 sites. For n input
pairs, every initial site below −1002−1784n has its original background
value. Above site 1 the row is blank.

## Simultaneous old and new operations

For any r put J = 2^(2+24r). At tick 16J all rays from −24r upward
are back at their original values. The first r transactions thus run
again. At tick 16J + 16i + 12 for i < r, the returning pair i and the
fresh pair J+i both display their written triples, exactly 24J sites
apart. The return follows from the triangular dependence on higher
rays and the blank right tail. J is a sufficient bound.

A diagnostic edit of the returning triple can redirect subsequent
writes in this returning pass. The concurrent fresh writes remain
unchanged through the comparison interval. The bounds hold for every
r on one fixed input.

For the example above, the top 48 command rays already return after
262,144 ticks. Their initial word is `0xca21f9bca45f`, with zeros
above it. Lean verifies this return by packing 64 copies at successive
offsets of 4,096 ticks and checking all the joins including the last.
The [tests](../../../tests/python/watch_head/test_watch_head_mux.py) independently follow both
locations with the native runner through tick 262,176. Here are the
two simultaneous second writes at tick 262,172.

| Diagnostic at tick 262,156 | Returning AB | Fresh AB |
| --- | --- | --- |
| None | 11 | 11 |
| Flip returning A | 00 | 11 |
| Flip returning address | 00 | 11 |
| Flip returning B | 11 | 11 |

## Lean results

Import [WatchHeadMuxExample](../../../Rule30/WatchHeadMuxExample.lean).
The namespace is `Rule30.HeadMux`.

| Module | Main results |
| --- | --- |
| [Mux](../../../Rule30/WatchHeadMux.lean) | `old`, `reread`, `preload`, `written`, `Stored.emit` and `handoff` give the literal writes and readout. |
| [Switch](../../../Rule30/WatchHeadMuxSwitch.lean) | `Guard.shield`, `shield`, `Before.swap` and `Guard.emit` prove isolation and address control. |
| [Tape](../../../Rule30/WatchHeadMuxTape.lean) | `cycle`, `reverse`, `supply`, `fixed` and `tails` cover the whole input and both fixed backgrounds. |
| [Run](../../../Rule30/WatchHeadMuxRun.lean) | `Loaded.run`, `Loaded.switch`, `visit`, `observe` and `unbounded` put the transition on every ordinary launch. |
| [Causal](../../../Rule30/WatchHeadMuxCausal.lean) | `signals`, `Active.compare`, `Active.forever` and `physical_edit` characterize the response to a single edited triple. |
| [Replay](../../../Rule30/WatchHeadMuxReplay.lean) | `returns`, `parallel`, `replay_edit` and `fresh` prove arbitrarily long simultaneous passes and the comparison bound. |
| [Example](../../../Rule30/WatchHeadMuxExample.lean) | `example_bits` and `example_return` verify the specific 48-ray word and its shorter return. |
