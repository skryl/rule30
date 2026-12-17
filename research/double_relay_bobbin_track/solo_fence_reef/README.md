# Ternary programs on a common periodic background

The observer looks for two consecutive zeros at site 0. Use
`010110100111100` from site 0 in increasing order, repeated in both
directions. That row produces `01111` forever at the observer. The
finite programs below change only a finite interval **east** of site
1. No command depends on the three raw operand bits.

There are two guarantees, with different scopes.

* An arbitrary stream of pairs gives an unbounded first-hit test for
  the first active generated gate. An entirely inactive stream is
  silent forever.
* A finite list of arbitrary ternary maps gives a decision at a
  uniform deadline for its size. On a high result the first 00 starts
  at that deadline. A low result excludes every 00 through the
  deadline. It can still produce a later 00.

All dates below name the first sample of the adjacent pair.

## The physical selector

Take stock through site `d−1` with `d=15n+2` and `n>0`. Supply
three completely free input bits `a,b,c` at `d,d+1,d+2` and any
continuation. Four ordinary Rule 30 ticks give the bit

```
v = if b then a else c
```

at site d. After six ticks the same stock phase and three-bit interface
appear three sites west with inputs `0,!v,1`. The second gate
therefore uses the generated result as its own selector. For all
`k ≥ 0` the cell at `d−3k` and tick `4+6k` equals v. In particular
the first `5n+1` gates connect the input to site 2. A separate replay
can overwrite the first voltage after tick 4. That single cell
selects the outcome at tick `30n+5` at site 0. All earlier tests
remain negative in both copies.

The proof uses a three-site cap, `001`, that moves three sites west
in six ticks. A single initial high at site `15n` can instead start a
flight ending at `30n`. For either aperture the suffix beyond the
trigger can be arbitrary. For the inactive case, the
[shield](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefShield.lean) keeps
one extra site of stock through each flight interval.

## Independent data on one row

At sites `17+15j` and `18+15j` for every natural j place a pair
`a_j,b_j`. Its adjacent third cell is a stock one. Even with all
pairs present, at tick 4 the cells `17+15j` are exactly the generated
bits `a_j OR (!b_j)`. Their four-tick cones do not meet any other
pair. If j is the first high result, the first 00 starts at
`30(j+1)+5`. No other high farther east can change this. With no
high result the row is the untouched stock. This includes infinite
streams, with no assigned observation horizon.

## Programmable gates

A command occupies nine incoming rays and updates a three-site
register in six ticks, shifted three sites west. Register names and
their increasing-site words are 0 = `000`, 1 = `001`, 2 = `011`.
A transition string lists the three output names in input order.

| Command | Low-first packed word | Transition |
|---|---:|---|
| flag | `0x080` | `001` |
| swap | `0x085` | `210` |
| keep | `0x1ba` | `002` |
| cycle | `0x1f1` | `120` |
| select | `0x11e` | `212` |

The first four commands generate all 27 maps in **exactly three
commands** each. Select can start on any raw triple, producing state
1 for a high multiplexer result and 2 for low. A program starts
with select, applies the requested maps in order, and pads the
command count to a multiple of five by further selects. These leave
the predicate “state equals 1” unchanged.

For k requested maps put `r = 1 + floor(3k/5)`. The resulting row has

* `5r` commands taking `30r` ticks
* input sites `225r+2` through `225r+4`
* a final detector flight starting at site `210r+2`
* deadline `450r+5`.

The [inverse stock lemma](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefBack.lean)
bounds the initial western control by seven sites per tick for this
phase. It also applies to the unexecuted suffix at intermediate
ticks. This certifies the entire startup and yields the same periodic
stock through site 1 for every program. The command words are
compiled by triangular left inversion. Simply concatenating them
would give a different field. The three operands can be changed
independently after compilation. While running, the remaining
commands also survive a separate replacement of any generated
ternary token. The two binary token alternatives differ at just one
site.

## Replay and limits

```sh
python3 -m research double_relay_bobbin_track_solo_fence_reef 101 120 201
python3 -m research double_relay_bobbin_track_solo_fence_reef 100 120 201 --extra 150
python3 -m research double_relay_bobbin_track_solo_fence_reef 100 120 201 --edit 1 1
python3 -m research double_relay_bobbin_track_solo_fence_reef 100 120 201 --flip
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_fence_reef.py'
```

The examples change only one raw data site. Both use launch site
452 and deadline 905. On `101` the first 00 starts at 905. On `100`
it starts at 920, illustrating why the deadline matters. Replacing
the token just after the first command by 1 or flipping the generated
final voltage brings the second run's first report to 905. Ordinary
trajectories have no edits. The replay separately verifies every
six-tick register word, every copied voltage and the full sensor
column.

The same-stock chain preserves a selected bit indefinitely. The
finite programs use fresh control for each extra map. Neither result
establishes a recurring arbitrary cyclic tag computation on a
periodic background.

## Lean entry points

Import `Rule30.DoubleRelayBobbinTrackSoloFenceReefStream` in namespace
`Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef`.

* [Flight](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefFlight.lean)
  gives `loose` and `first`. [Port](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefPort.lean)
  gives `Port.edit`.
* [Mux](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefMux.lean) gives
  `Base.returning`. [Chain](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefChain.lean)
  gives `Base.reuse`, `Script.Ready.pulled` and `Script.Ready.restart`.
* [Universal](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefUniversal.lean)
  gives `Script.complete` and `Script.machine`.
  [Program](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefProgram.lean)
  gives `Script.common`, `Script.controlled`, `Script.finite` and
  `Script.response`.
* [Stream](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefStream.lean)
  gives `Stream.together`, `Stream.report` and `Stream.exact`.
