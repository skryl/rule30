# A generated mark after arbitrarily many writes

[Flare](../flare/README.md) can separate a first generated mark from
a live unmarked cycle. Use the same detector, spacer, cyclic table and
exteriors on both branches. The detector watches `0011` at absolute
sites −2 through 1 at **every ordinary Rule 30 tick**.

For each m ≥ 0, let t = 3(m+1). The two tapes have length t+1.
The cyclic appendants are `1`, `1`, `01` with phase 1 marked.
Every input starts in phase 0.

| Input | First marked command | First physical alarm |
| --- | --- | --- |
| `101 (101)^m 0` | t+1, on a generated one | 205+209t |
| `001 (101)^m 1` | Never, nonempty cycle | Never |
| Empty | Never | Never |

Each nonempty tape produces m+1 appends of `01` before step t.
On the positive branch, every initial symbol has been removed
by the first mark. On the negative branch, the source continues
to append `1` and `01` every three commands forever. The proof
covers every prior physical tick and the unbounded future of the
negative branch.

## Source and encoder

A complete unmarked `101` block appends `101`. An initial `001`
block appends `01`. At step t the remaining tapes are therefore
`0 (101)^(m+1)` and `(101)^(m+1)` respectively. The zero on the
first tape exposes the one written by the first instruction.
The other tape returns to itself after three commands.

The input patch starts at site 9. Its length is 44+103t. The left
period has 143 cells and the right exterior is blank. Use the
[inverse preparation](../flare_prefix/README.md) for t ticks
with the contact at 9+104t in the destination. The destination's
first 18 bits, packed low site first, are `0x1dab8`.

The encoder copies the **last, first, last** input bits in that
order. These are exactly the first three source symbols at step t.
No source execution is needed to fill them. On an empty input the
copied word is empty and t = 0. For the copied word v, retain the
25-bit moving ray starting at offset 18 given by

```
walk(55 << 19, 4 * launch(0, v) + 1)
```

Tap 8 only needs the launch age modulo 512. This explains why all
higher tape symbols can be dropped at this cut. The raw header 55
has both end bits one, enclosing the four literal appendant bits
`1101` in increasing site order. The moving reader knows the fixed
instruction lengths 1, 1, 2. It recovers the appendant data from the
row. The generic raw reader also works for other length lists.

During the prepared prefix, two boundaries and the last sixteen
cells suffice to reconstruct the current source configuration
without a supplied command index. The distance between the first
departure from the wall and the rightmost one is nine more than
in the [zero-prefix example](../flare_prefix/README.md).
The six-cell word 42 at that departure appears exactly at step t.
The passive reader can inspect an arbitrarily wide region. The
four-cell alarm uses neither the reader nor its boundary search.

## Promotion and silence

The terminal Queue begins at physical tick t. The source zero on the
positive branch takes three period-four strobes. At tick t+12, the
marked head is visible to the Queue reader. Its data tap has changed
from one to zero as it moves from site 47+104t to 48+104t. In a
separate ordinary orbit, replacing this head by zero while keeping
its tail fixed changes the tap and leaves all higher cells equal.

**The negative branch has the same two tap values.** It has already
entered a permanent stationary shield nine ticks after the terminal
Queue begins. No later activity can produce a false alarm. The
positive branch instead reaches the first low contact at index
16+19t, followed by the stationary alarm at tick 205+209t.

Changing the single tap at promotion in a separate diagnostic
trajectory delays the first alarm to 557+209t. This demonstrates
a timing effect. The changed run still reports. The simulation and
the ordinary detector never change a cell.

## Scope

The input length sets the whole prepared prefix. Those t source
steps use the inverse boundary construction. Only the subsequent
commands use the moving Queue waits. The endpoint wiring is specific
to these two families. In particular `0101` and `0011` encode to
identical rows, although the former reaches phase 1 on a one and
the latter loops silently. The proof includes this counterexample.
A signal for a general computation with an unknown first marked
command remains open.

## Reproduction

```sh
make orbit_fast
python3 -m research compass_queue_flare_relay --count 0 --diagnostic
python3 -m research compass_queue_flare_relay --count 32 --diagnostic
python3 -m unittest discover -s tests -p test_compass_queue_flare_relay.py
lake build Rule30.CompassQueueFlareRelayResult
```

The [replay](compass_queue_flare_relay.py) independently checks
finite cones. With m = 32 the first mark is at source step 100,
the first ordinary alarm at tick 20,896 and the diagnostic alarm
at 21,248. Permanent silence and arbitrary lengths are Lean results.

| Module | Results |
| --- | --- |
| [FastRaw](../../../Rule30/CompassQueueFastRaw.lean) | Generic raw table, exact commands and moving observer |
| [RelaySource](../../../Rule30/CompassQueueFlareRelaySource.lean) | Source path, generated head, repeated writes and infinite cycle |
| [Orbit](../../../Rule30/CompassQueueFlareOrbit.lean) | Wiring, tap 8, tap 4, header, shield and ordinary response |
| [Promote](../../../Rule30/CompassQueueFlarePromote.lean) | Physical promotion, changed head comparison and diagnostic |
| [Pair](../../../Rule30/CompassQueueFlarePair.lean) | One finite patch encoder, equal preparation depth, all prior ticks |
| [Live](../../../Rule30/CompassQueueFlareLive.lean) | `Relay.simulation`, `Relay.localized`, `Relay.emptyCase` |
| [RelayRead](../../../Rule30/CompassQueueFlareRelayRead.lean) | `Relay.entry`, `Relay.decoded`, `Relay.source` |
| [RelayResult](../../../Rule30/CompassQueueFlareRelayResult.lean) | `Relay.unbounded`, `Relay.recurringRead`, `Relay.rejected`, `Relay.alias` |

These Relay names are under
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare`.
