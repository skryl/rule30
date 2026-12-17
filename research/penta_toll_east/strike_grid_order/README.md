# Two noncommuting appendants with a fixed Rule 30 alarm

[Order.certificate](../../../Rule30/PentaTollEastStrikeGridFifoOrder.lean)
covers **every finite input** to the cyclic tag program `1010,000`.
Each command removes one symbol. A high appends U = `1010` on an
even command and V = `000` on an odd command. A low appends nothing.
The first command is even. The source halts on the empty tape.

The initial row has fixed 728-bit and zero exteriors. During the
entire run one spatial detector checks one word on sites −118687
through 7. [Order.occurrences](../../../Rule30/PentaTollEastStrikeGridFifoOrder.lean)
gives all hits at all raw ticks. At every live command start a
three-site function of that row shows the actual head.

    if x(−1) then x(−16) else x(7)

The detector is independent of command timing and the source phase.
A separate current-row decoder identifies every command time. Its
width grows. The physically tested head uses only the three sites.

## An ordering decision

The two five-bit inputs below have the same initial bit, length,
number of even-position highs and number of odd-position highs.
They produce opposite outcomes.

| Input | First generated tape | Second generated tape | Later behavior |
|---|---|---|---|
| `00011` | V U | U U | Each new generation doubles |
| `00110` | U V | V V | Six zeros drain, then a report |

V has odd length, so it reverses the phase that U meets. U has two
highs in the same phase. Both generate U or both generate V. Thus
the second generated tape consists of pairs UU and VV. The
[source proof](../../../Rule30/PentaTollEastStrikeGridFifoOrderLaw.lean)
checks the complete FIFO operations including both appendants.
After at most one further generation the last zeros disappear or
a sequence of U blocks doubles forever.

[Order.unbounded](../../../Rule30/PentaTollEastStrikeGridFifoOrderSize.lean)
shows that every survivor exceeds every prescribed queue length
on that same orbit. Conversely, every halt occurs within `85*m`
source commands, where m is the input length. These two properties
are compatible. The growing tail has a repeating sequence of heads
and does not test its own increasing multiplicity. This program
therefore remains decidable.

## How the first bit controls generated symbols

[The installer](../../../Rule30/PentaTollEastStrikeGridFifoOrderScript.lean)
expands the suffix through a bounded number of passes. It prepares
positions for the initial word, its first and second generated
sweeps, and a final zero sweep when required. This is more work
than the one-literal-per-command loader for
[Growth](../strike_grid_growth/README.md). It explicitly
computes suffix productions and their phase changes during
installation. The list has at most `85*m` entries. Each entry is
converted into a western Rule 30 instruction by inverse synthesis.

The first bit is reserved for the initial packet, at site 7.
[Order.difference](../../../Rule30/PentaTollEastStrikeGridFifoOrder.lean)
proves that changing it leaves **every other initial cell**
unchanged. Its optional U and the descendants of that U have
reserved slots in both installations. A [physical gate](../../../Rule30/PentaTollEastStrikeGridFifoOrderPath.lean)
can deliver a high to site 7 only when the saved bit at site 2
authorizes it. Otherwise the optional slot is quiet. All these
slots preserve or update the flag by an actual Rule 30 transition.
The [simulation](../../../Rule30/PentaTollEastStrikeGridFifoOrderRun.lean)
absorbs unused slots into neighboring positive time intervals.

For `00` and `10`, the first two instructions are identical. By
the end of the second slot, the first run has no generated U and
the second has one. The first reaches the alarm and the second
grows indefinitely. The common western instructions alone cannot
select that outcome.

## Reporting times

Write B = 524288 and let L be the number of scheduled entries.
After L slots, a final interval lasts until the next strictly
larger multiple of seven slots, N. On a halted input the plate
fires at precisely

    B*k + 69537     for L ≤ k < N.

There are one to seven reports. All are strictly after the empty
boundary. There are no later reports. On `00110` the source takes
18 commands. The installer reserves 29 slots, including optional
and control slots. The first report is at tick 15,273,889.

A live tape reaches the protected periodic field. The remaining
heads alternate every seven ticks. The protected site −1 and
site −16 determine the signal through
[Order.alternate](../../../Rule30/PentaTollEastStrikeGridFifoOrderLift.lean).
The same [anchor](../../../Rule30/PentaTollEastStrikeGridFifoAnchor.lean)
used by Growth excludes every false plate during and after the
change of control.

## Recovering the queue on one row

[Record.identify](../../../Rule30/PentaTollEastStrikeGridFifoOrderBoundary.lean)
returns the exact source command number, including the first empty
boundary, or no command. It works on **every raw tick**. Its inputs
are the current strip from site 7 to the rightmost one and that
one's coordinate. The latter is 8 + t, since the original sentinel
travels right one cell per tick. No earlier observed rows, original
length or supplied instruction list are needed.

To decode, invert the strip from its right edge. At every completed
input slot the west can be [tested on two hypothetical packets](../../../Rule30/PentaTollEastStrikeGridFifoOrderMark.lean).
Only the last input instruction conditions the next symbol on
the saved bit. This identifies the original endpoint without any
stored length field. The first terminal slot also distinguishes an
empty input. [Record.read](../../../Rule30/PentaTollEastStrikeGridFifoOrderRecord.lean)
proves that exactly the consumed input prefix is available.

Before that endpoint the commands take B ticks each. Afterwards
the decoder recomputes the bounded plan from the recovered word and
counts its visible slots. It accounts for the long transition to
the seven-tick rhythm and checks that the source has not stopped
earlier. [Record.aligned](../../../Rule30/PentaTollEastStrikeGridFifoOrderTrace.lean)
proves the simulation relation at exactly those dates.

[Record.operation and Record.growing](../../../Rule30/PentaTollEastStrikeGridFifoOrderRead.lean)
recover the complete tape and phase at each generated command,
prove the exact next-configuration relation and show unbounded
decoded length on every survivor. The decoder performs inverse
evolution and source replay. Its computations are external to the
automaton. The repeated alternating heads do not actively compare
or branch on that unbounded length.

[Work.head and Work.occurrences](../../../Rule30/PentaTollEastStrikeGridFifoOrderWarm.lean)
also show that **arbitrary initial changes from site 8 eastward**
preserve the physical head at every live command and the full set
of raw reporting times. This includes work regions extending
arbitrarily far to the right. The archive uses its specified right
edge. An arbitrary change can destroy that edge while leaving the
head and plate intact.

## Replay

```sh
python -m research penta_toll_east_strike_grid_order 00011
python -m research penta_toll_east_strike_grid_order 00110
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_order 10 --raw 2
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_order -v
lake build Rule30.PentaTollEastStrikeGridFifoOrderWarm
```

The [replay](penta_toll_east_strike_grid_order.py) checks transmitted
heads against the literal queue. Raw mode evolves the specified
number of exact Grid light cones and checks the packet boundaries,
plate and pin. The [tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_order.py)
include all binary inputs of length at most eight. They separately
check the optional physical delivery for the first-bit controls.

[Echo](../strike_grid_echo/README.md) adds a five-sample
periodic prompt test and two arbitrarily late moving readouts on
this very orbit.
