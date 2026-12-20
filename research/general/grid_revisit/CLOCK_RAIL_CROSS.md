# A generated zero test controls the next register value

A counter can run an infinite sequence of unit additions, holds, legal
subtractions, and **conditional reloads**. A reload tests the value produced
by the preceding instructions. Its input is a raw Rule 30 cell. If the
counter is zero the reload writes `base + extra`. Otherwise it writes
`base`. Both numbers come from the next block of the original row. No
observer supplies the test result or changes the row.

The reload consumes the old count. The unit commands preserve the count
up to their signed change. Subtraction in this stream requires a positive
input. If the first illegal instruction would be a subtraction at zero,
Lean still gives the raw zero test at that instruction. The stream has
no proved continuation past that point.

## Replay

Run from the repository root with `orbit_fast` built for acceleration.

```sh
python -m research.general.grid_revisit.grid_revisit_clock_rail_cross
python -m research.general.grid_revisit.grid_revisit_clock_rail_cross -j 1
python -m unittest discover -s tests/python/general -p test_grid_revisit_clock_rail_cross.py
```

For the same western program, changing the starting count changes both
reloads. The table gives the counts decoded at successive boundaries.

| Operation | Input 0 | Input 1 |
| --- | ---: | ---: |
| Start | 0 | 1 |
| Add one | 1 | 2 |
| Subtract one | 0 | 1 |
| Reload with extra 2 and base 1 | 3 | 1 |
| Subtract one | 2 | 0 |
| Reload with extra 1 and base 0 | 0 | 1 |
| Hold | 0 | 1 |

The ordinary replay reads every contact and decodes every count separately
from the observed pairs. It uses a common finite rewind and one forward
Rule 30 run through the requested layers. In this short run the command
boundaries appear in reverse order. The original input also realizes them
in increasing order, at exponential dates. The latter statement uses
the exact inverse-scan theorem. The replay does not step through those
exponentially many ticks. Separate `force` runs replace only the first
reload contact at its observation phase. Either initial input can then be
made to yield either suffix in the table.

## Geometry

Two adjacent sites define a trit. In west-to-east order the trits 0, 1,
and 2 mean 00, 01, and 1x. A boundary carries the period-15 word
`020212121210212` in reverse time. The rear count J is the number of
these words before the exact end marker `2221022102020002121212`.
The other side of the same boundary has a forward count I and a
different marker. A command advances to another boundary with the
same interface, so a reload can precede or follow any legal command.

| Command | Rays used | Inverse depth | Rear result |
| --- | ---: | ---: | --- |
| Add one | 4,275 | 517 | J + 1 |
| Hold | 4,275 | 517 | J |
| Subtract one | 4,275 | 517 | J − 1 for J > 0 |
| Reload with extra K and base M | 1,300 + 2,932 K + 3,493 M | 138 + 330 K + 435 M | M + K if J = 0, M otherwise |

A unit command adds 229 to I regardless of the input. A reload also
replaces I, by `154 K + 67 + 188 M`. The model currently has one live
branch condition, the zero test of J.

The contact is high when J is positive. At a unit command its location is
771 rays beyond the current boundary and its inverse depth is 89 beyond
the current depth. At a reload it lies on the current boundary, one
inverse tick deeper. For the original unshifted row let P be the next
boundary, D the contact's total inverse depth and R its ray. The actual
tick and site are `t = 2^(P + 772) − D` and `t − R`. These probes move and
require a schedule. They are external readouts. The conditional reload
operates whether or not the probes are sampled. This construction has no
intrinsic stationary halt detector or compiler for a universal program.

## Proofs

All names below are in `Rule30.Grid.Revisit.ClockRail.Parity.Cross`.

* [Register.command and Register.read](../../../Rule30/GridRevisitClockRailParityCrossRegister.lean)
  prove the two-record signed update and its contacts.
  [Pass.transfer](../../../Rule30/GridRevisitClockRailParityCrossPass.lean)
  and [Drain.transfer](../../../Rule30/GridRevisitClockRailParityCrossDrain.lean)
  give separate one-shot gates with different initial conditions. The
  one-shot drain saturates at zero. Its launch condition is stronger
  than that for a unit command in the stream.
* [Register.Select.active](../../../Rule30/GridRevisitClockRailParityCrossSelect.lean)
  recovers both markers and arbitrary remaining material. It uses the
  earlier [signal contact](../../../Rule30/BobbinRelayRailTwinStageSignal.lean).
* [Dispatch](../../../Rule30/GridRevisitClockRailParityCrossDispatch.lean)
  specifies the interface and the input loader.
  [DispatchStock](../../../Rule30/GridRevisitClockRailParityCrossDispatchStock.lean)
  constructs the infinite stream one finite prefix at a time.
* [DispatchRun](../../../Rule30/GridRevisitClockRailParityCrossDispatchRun.lean)
  proves all finite prefixes on one row, including strictly increasing
  physical observation times. [DispatchWrite](../../../Rule30/GridRevisitClockRailParityCrossDispatchWrite.lean)
  identifies the raw operand in the unmodified run and proves the
  counterfactual one-cell intervention.
* [DispatchExterior](../../../Rule30/GridRevisitClockRailParityCrossDispatchExterior.lean)
  translates the head to site zero. All starting counts then have
  exactly the same western stock for any fixed program. An eventually
  repeating program gives a fixed periodic western exterior, and the
  eastern exterior is blank past a finite input.
* [Cross.add](../../../Rule30/GridRevisitClockRailParityCross.lean)
  is a separate forward-time gate. A rear test can enable one front
  increment while preserving an arbitrary front magnitude.
  [Square](../../../Rule30/GridRevisitClockRailParityCrossSquare.lean)
  supplies two independent operands over any finite square with an
  offset on the front. This gate has its own launch condition.
