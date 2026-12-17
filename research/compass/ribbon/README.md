# A raw remote Toffoli and its next target

At tick 202 the initial cells at 0, 1 and 184 reappear at 202, 203 and
386 with just the first of these three values updated. In input order
`C, A, B` the new values are `C XOR (A AND B), A, B`. All three inputs
are independently chosen ordinary bits. Every site from 2 onward except
184 is bit `(1+j) mod 101` of `863665196630573900275863889223`, read
least significant bit first. The entire left exterior is arbitrary.

In the long version, at tick 3232 the remote control is at initial site
2911. The four arbitrary initial cells at −4 through −1 are restored at
sites 3228 through 3231. For every nonnegative integer r the duration is
`202·16^r`, the remote site is `(9·duration+22)/10`, and the preceding
`4r` cells are restored. Intervening cells in the carrier may change.

## Using a previous result

A fixed 18-cell launcher immediately before the remote bit gives a
stronger interface. Everything beyond that bit can be arbitrary, even
the wake of a previous calculation. The distance is now
`57 + 9·(duration−38)/10` with `duration = 808·16^r`. Flip the bed
cells in the final 18 sites before the remote bit according to the
low-to-high bits of 38625 for positive control, or 75489 for negative
control. The target becomes `C XOR (A AND (negative XOR B))`. The
adjacent control A and the preceding `4r+2` raw cells return intact.
This version makes no promise about the remote cell after it is read.

For example at duration 808 the remote input is cell 750. On tick 808
the recovered bits at 806 and 807 stand beside the new value at 808.
On tick 809, site 807 is the XOR of the first recovered bit with the OR
of the second and the computed value. Setting the first recovered bit
to one makes this a NOR. Both layers execute on one orbit.

## Composing the gates

`Train.compile` places an arbitrary finite list of stages left of site
zero, where the starting input lives. Each stage has a signed launcher,
a literal side bit and a literal target bit. Each computed target becomes
the next remote operand. At every stage boundary `Train.compile.execute`
proves that the moving register has the prefix value and the entire
unread suffix is physically present in the current row. Both exterior
half-lines may be arbitrary. With the period-101 bed outside the finite
patch, `Train.compile.repeat` gives the final answer every common period
on the same moving ray.

Each stage length depends only on the number of stages left.
`Train.compile.toggle` proves that toggling any side or target changes
only its own initial site. At the common setting with initial input one,
all side bits one, all targets zero and positive control, the output is
one. Flipping any single one of these 2n+1 input bits makes the answer
zero. The two launchers and any periodic spacers remain untouched.

The bounds grow extremely quickly. To protect L unread physical cells
we take `r = floor((L+1)/4)`. Even two full stages use a very large
duration. This proves a finite cascade with a one-bit running state.
It supplies no procedure for increasing the number of gates during
the run or for using unbounded writable memory in one computation.

## Why the data return

Write ray j at time t for site j+t. In this frame each bit toggles
by the OR of its two right neighbours. Compare the row with a second
row differing only by replacement of sites 2 onward by the unmodified
bed. On the comparison row, rays 1 and above repeat every 101 ticks.
The period may double at most once per further arbitrary bit toward
the left. Choose the duration to restore the intended memory strip.

A single changed bed cell or one of the two short launchers sends a
right-going signal whose first arrival is at the final update. The
comparison still holds to the left during all earlier ticks. Just
before the last update the three consecutive rays at 0, 1 and 2 are
the complements of C, A and the selected remote control. Rule 30 now
gives exactly the desired toggle. The launcher verification allows
every continuation to the right of B.

## Checks

All Lean names below are under `Rule30.Rotor.Front.Pair.Compass.Ribbon`.

| File | Result |
| --- | --- |
| CompassRibbon | `Signal.fire` gives the controlled write and memory restoration |
| CompassStockPulse | `single.signal` transports the literal isolated bit |
| CompassToffoli | `Mounted.toffoli` also retains the remote control |
| CompassCargo | `Cargo.launch` verifies both 18-site launchers |
| CompassCable | `Cargo.Wired.fire` permits an arbitrary wake |
| CompassTrain | `Train.compile.execute` and `Train.compile.final` run every finite stage list |
| CompassPins | `Train.compile.toggle` and `Train.specimen.essential` verify raw input changes |
| CompassBand | `Outcome.second`, `Outcome.reuse` and `Train.compile.repeat` verify subsequent operations and repetition |

Run `python -m research compass_ribbon` for all input triples at the first two
sizes of each variant. `docs/compass_ribbon.mjs` exports
`ribbonSeed(c,a,b,mode,memory,wake)` and
`ribbonLayout(mode,memory.length)`. Modes are `bare`, `positive` and
`negative`. Memory and wake strings are ordered by increasing site.
The bare variant requires an empty wake. The layout chooses the first
of the two tested sizes that can restore the supplied memory.
