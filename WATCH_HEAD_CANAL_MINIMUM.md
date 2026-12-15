# The least rate for one independently writable program switch

The eight-tick header in [Canal Wire](WATCH_HEAD_CANAL_WIRE.md) is
optimal for the following layout.

* Compare two Fast clocks of the same rate `P` and header origin `d`.
* The first data tap `tap 1` stays at the same address.
* The initial rows have eventually blank eastern tails. They can
  differ at only one cell, strictly above `d`.
* The entire stationary detector lies strictly below `d`.

If the detector ever fires on exactly one of these rows, **P is at
least 8**. In fact, for any rate below 8 every site strictly below
`d` has the same value on both rows at every tick. This includes any
fixed finite detector there. No upper bound on the time or distance
is assumed.

Wire attains 8 on each choice of `b` with tape `1b`, comparing
`(0, ε, ε)` to `(1, ε, ε)` and marking phase two. The shared initial
pin is site `d+1` and only its value changes. Its raw read is at
tick 7. The first data tap is at `d−3`. The stationary pair `01` at
sites 0 and 1 stays silent forever on the zero program and fires on
the one program.

## Proof

For period two, the time trace of the last two header cells
determines the next phase of a small western boundary. Compare
the rightmost change after four ticks against the four nearest
western cells. Its position is the first data tap. A finite check
shows that equal tap positions force the two outgoing bits of
the boundary to agree for eight ticks. The boundary repeats after
eight ticks, and ordinary Rule 30 propagates the agreement to all
lower sites. This case even allows arbitrary simultaneous changes
strictly above `d` and arbitrary infinite eastern tails.

For period four, a four-tick return on five consecutive rays forces
a two-tick return at the second ray. This local implication uses
only thirteen input bits. Consequently all rays strictly above `d`
repeat after two ticks. The origin itself may have period four.
Six western cells determine enough of the rightmost change after
eight ticks. The finite boundary now repeats after sixteen ticks.
The argument allows arbitrary changes above `d` provided at least
one of the first two sites there remains fixed. This includes every
single-cell change. Again the eastern tails can be arbitrary.

For eventually blank eastern tails, dropping an odd factor from
the clock rate preserves every tap. A highest discrepancy keeps
its position in the moving frame under an odd number of repeats.
A remaining rate of one forces every bit above the origin to zero.
This covers all positive rates below eight.

Import `Rule30.WatchHeadCanalMinimum` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal`.
The main theorems are `Minimum.Switch.trace`, `Minimum.Switch.bound`,
and `Minimum.sharp`. The two stronger cases are
`Two.Paired.stationary` and `Four.Paired.stationary`.
The result concerns this fixed layout. Moving the first data tap,
changing several program cells, or placing a readout inside the
header can change the problem.
