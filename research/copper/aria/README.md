# A direct contact at any genuine terminal return

The [standard Script compilation](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean)
of the four-instruction Mirror program has two counter inputs X and Y.
The interpreted program halts exactly when X ≤ Y. On that branch its
eight-rule tag execution eventually enters a forty-command cycle.
At each return the actual queue contains the eight bits `10000000`
at phase zero.

**Every such return can supply the physical sender bit itself.** On
the installation targeting return r, the sensor that reads the moving
head of command r occupies the exact Rule 30 cell of the sender input
at the exact launch tick. The stationary detector gives its first
report before this command finishes. In a separate diagnostic run,
flipping only that head at that tick makes the detector silent forever.

Each requested rank gives a separate installation. The geometry and
ruler adjustment depend only on the requested rank and input width.
They are identical on the two counter orders. No source execution is
used to compute the adjustment.

## What the rank parameter means

The [layout](../../../Rule30/CopperAriaLayout.lean) accepts any requested
nonnegative r. On **all** requests, the fixed spatial detector at
sites 0 and 1 reports `01` eventually if and only if X ≤ Y. For X > Y
both that detector and the two-column [heartbeat test](../bellows/README.md)
stay silent forever. The same orbit has an [unbounded literal head
interpretation](../../../Rule30/CopperAriaPath.lean) from tick zero, including
all the initial interpreter sweeps.

The stronger assertion about the source of the contact requires that
command r actually be a terminal return. The [main results](../../../Rule30/CopperAriaResult.lean)
are `send`, `returns` and `paired`.

| Condition | Conclusion |
|---|---|
| Command r is a genuine terminal return | The returned head is the sender input. A single-cell diagnostic flip suppresses the entire verdict. |
| X ≤ Y | There is a j such that every request j+40k targets such a return. |
| X < Y | The swapped input stays silent on each matching layout. Flipping the quiet contact pin produces a report. |

On the installation targeting a genuine return, **the same run**
continues through all subsequent terminal triples. Every later high
command also encloses a complete stationary heartbeat failure. Those
additional reports follow from the first outgoing packet.

## Fitting the time of contact

Write E for the age of the standard input with the two counters in
ascending order. The [width result](../scale/README.md) determines that
reference age for either order. For actual returns, r is necessarily
beyond the first seek and beyond the short startup bound of the layout.

At the terminal seed the unadjusted strobe number is
517 · 2^r − E. A [shared shift](../../../Rule30/CopperAriaShift.lean)
of four modulo eight retains the first aligned polarity and reverses
the second. The [reference bisection](../../../Rule30/CopperAriaTune.lean) fixes
the required polarity at rank r+1. This forces the [Refrain](../refrain/README.md)
correction at the high launch to be exactly 4 · 2^r. The physical time of
the direct contact and first reception is therefore

```text
T = P · (521 · 2^r − E)
D = 259T + 331
```

Here P is the fixed binary strobe period of the program. The first
spatial report occurs at D. The first complete two-column report
compares D−12 with D+1. The [next launch bound](../../../Rule30/CopperAriaDelivery.lean)
places both reports inside the current write. Neither detector receives
r, T, D, or a clock phase. Both inspect every tick.

In the [intervention check](../../../Rule30/CopperAriaVeto.lean), the original
parse accepts the singleton. The isolated head inversion excludes
every parse retaining a high at rank r. Every site at or west of zero
then keeps its thirteen-tick rhythm, including comparisons across the
time of the edit. No interventions occur in the ordinary executions.

## What remains open

The common reference is specialized to this counter-comparison program.
It can also trigger on a positive instance when the selected index is
outside the terminal cycle. The construction does not distinguish
genuine terminal openings by itself. A single installation discovering
and delivering an unknown return for arbitrary programs remains open.

```sh
lake build Rule30.CopperAriaResult
python3 -m unittest discover -s tests -p test_copper_aria.py -v
python3 -m research copper_aria
```

The [finite replay](copper_aria.py) checks reference calibration on
small moving clocks, the literal seed transition and separate ordinary
and edited plate cones. The full compiled orbit and unbounded time
claims are proved in Lean.
