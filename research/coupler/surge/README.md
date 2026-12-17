# Repeated westbound contacts from the actual Track bit

On the [fixed Twin](../../double_relay_bobbin_track/twin/README.md) Rule 30 encoding,
a genuine generated halt command launches an indefinite family of
physical westbound signals. No sender, clock spacer, assumed final
command number or run time is added to the input. On **that same orbit**
the signals reach arbitrarily many successive columns, one tick per
column to the west. One diagnostic change at the first physical
clearance of the command vetoes every subsequent receipt in its family.

**The two-site receiver still needs an external choice of location and
arming interval.** Each receipt uses fixed laboratory columns during
its own flight. Later copies begin farther east. Unbounded flight
length does not imply that these packets reach one fixed station.
The [Gate](../gate/README.md) qualification still uses the moving
Queue command clock.

## Receipt

Use a command `j` selected by the two raw marker pairs of Gate.
Put `k = 3j+1`, `D = distance(k)` measured from the Queue source,
and `L = floor(D/2)`. Let `S` be the Queue strobe period.
The family has physical origins at times

    T(n) = actual launch tick of j + S · 2^(3j) · (3+8n)

At such a time the source is at `T(n)−2`. The two-site station
starts at `a = T(n)−2−L`. Arm at any tick in the inclusive interval
from `T(n)` through `T(n)+j`. After the first high at `a+1`, accept
if `a` is high on both of the next two ticks. This is the [Copper
knock](../../../Rule30/CopperGuardKnock.lean) with a proved arming interval.
No timer or distance parity is needed once armed.

A zero head on the selected command is the halt signal. The next
actual cyclic launch is `T(0)`. Every later genuine launch, including
the final empty launch, also belongs to the family. A one head always
blocks receipt in this family. The full-program nonhalting theorem
excludes every receipt for every qualified index and every copy.
Other columns, off-phase trials and unqualified commands are outside
that exclusion.

## Why a physical signal propagates

At the chosen dates the Queue age is

    2^(3j+3) · (body(remainder)+1+n) + 2^k · head

High puts a one at the collision site. Low leaves a blank corridor
at least two cells longer. The eastern one advances west through the
blank cells. At the station the positive trace is exactly `L` zeros
followed by two ones. On the high case the two fronts meet and the
test fails, for either parity of D.

Each extra factor of four in the parenthesis on a low gives at least
one more westward step of the trace. For any length and any lower
time bound a later copy supplies that whole train. At genuine later
command `i` the train extends at least `floor(3(i−j−1)/2)` sites.
The [veto](../../../Rule30/CouplerSurgeVeto.lean) flips just the first-clearance
tap at the original command on a separate run. Its rightmost
difference follows the same storage ray, changing every later
collision while leaving the approach from the east untouched.

## Checks

[Front](../../../Rule30/CouplerSurge.lean) · [Clock](../../../Rule30/CouplerSurgeClock.lean)
· [Train](../../../Rule30/CouplerSurgeTrain.lean) · [Genuine launches](../../../Rule30/CouplerSurgeLaunch.lean)
· [Fixed Twin](../../../Rule30/CouplerSurgeResult.lean) · [Two sites](../../../Rule30/CouplerSurgeReceiver.lean)
· [Arming and diagnostic](../../../Rule30/CouplerSurgeArmed.lean)

```sh
lake build Rule30.CouplerSurgeArmed
python3 -m unittest discover -s tests -p test_coupler_surge.py
```

[Replay](coupler_surge.py) evolves short Queue panels from the bare
header. For the empty header payload and low singleton, a copy at
tick 16,385 reaches sites 16,377 through 16,374 with first highs at
ticks 16,391 through 16,394. The tests check direct traces, quiet
controls and single-site vetoes. The full fixed-Twin sizes are
handled symbolically in Lean.
