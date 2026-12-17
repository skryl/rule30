# A stationary recurrent detector

At **every tick**, look for `001011` at sites −2 through 3. On the
rows below the final site is the newly computed bit of a two-state
machine. It both selects the current report and affects all future
reports. The experiment can run indefinitely from one finite input
with fixed periodic tails. It needs no external clock to recognize
a report.

The comparison is with the complement command X of
[Well](../seven_well/README.md). The stationary row is **different**
from the moving Spring preparation in Well. Here the two rows share
a control recurrence, including its response to edits. This gives
an order-preserving correspondence of all marked source events with
all detector firings. It does not identify the complete right words
of Harbor and Spring or synchronize their raw tick counts.

## The exact ordinary result

The namespace is `Rule30.Watched.Control.Seven.Edge.Harbor`.
For an input list `w`, let `n` be its length and `b` its first bit,
defaulting to zero. Those are the only two input features used.
The `Encoding` named `code` has a western period of 2,145 and a
blank eastern tail. In `stationary w` let `s = code.row w` and let
`y` be the ordinary binary CTS run for X on the Well tape for `b`.
There are strictly increasing binary times `j(k)` with

* `j(k+1) > j(k) + 2^(560*(k+1))`.
* At `j(k)` the head is one on a generated bit. Its phase is
  the value of site 3 of `s` evolved for `t(k) = n+22+15*k` ticks.
  The active instruction emits the corresponding digit.
* A binary time `i` is marked iff `i=j(k)` for some `k` at which the
  stationary detector fires at `t(k)`.
* A physical time `u` reports iff `u=t(k)` for some `k` at which the
  binary run is marked at `j(k)`.

The detector stays enabled throughout the initial delay. It first
reports at `n+22` for a leading one or `n+37` for a leading zero
(`first`). Reports then recur every 30 ticks. Unlike the unbounded
gaps in binary time, this physical sequence is eventually periodic.
Both input choices eventually report. This gives recurring positive
and suppressed choices, with arbitrarily late activation, but no
general halting reduction.

## The stationary machine

The temporal column at site 0 is `010111111111111`. Its western
inverse can be written by successive column pairs. For time `t`
and westward distance `i`, `field t i` is that pair. Increasing the
distance by 143 and time by seven leaves the pair unchanged for
`i ≥ 5`. The temporal period is 15. Two such shifts therefore give
a spatial displacement of 286 for one backward tick. After each
arbitrary command the inverse resynchronizes to this shifted fixed
tail (`Follows.shove`).

The preparation uses a finite checkerboard on the right, with
`21+n` cells. It waits for `n` high commands, executes the input bit
and eight more high commands, then enters the recurring regime.
Past the start of the regime there is no extra stock per visit.
A kernel check tracks 32 possible twelve-site prefixes per state,
allowing both values of the unknown eastern neighbor on every tick.
Sites −2 through 0 match `001` only at phase 13. There the eastern
sites 1 through 3 read `01b`. Two ticks later the preparation is
ready again for the complement of `b`.

A diagnostic may flip site 3 **after** any pre-edit reading.
`Ready.visit` shows that the next state is then the complement of
`b XOR edit`. `Ready.sync` compares arbitrary such diagnostics with
Well appendant choices. `Ready.opposite` redirects a single
generated instruction and changes a single cell at its corresponding
visit. Every later positive and suppressed choice is reversed, and
all later times on both sides are covered. Neither the ordinary
detector nor the ordinary source uses these interventions.

## Replay

```sh
python3 -m research compass_bell_aperture_seven_harbor 000000 --bit 1 --delay 17
python3 -m research compass_bell_aperture_seven_harbor 010000 --bit 1 --delay 17
```

The program generates the two-sided initial cone, runs the ordinary
bit-parallel Rule 30 update and checks the six-cell word every tick.
Mask ones request diagnostic edits. The tests check the fixed tails,
long delays, edits at many different visits and the actual Well
token scanner's decisions.
