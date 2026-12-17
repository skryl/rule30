# One physical bit changes a chosen two-counter handoff

For any finite two-counter table, initial registers and handoff number
n, there are two finite Rule 30 seeds of the same span differing at
one site. The [same walker](../counter_walker/README.md) reads
the same program, PC, registers and gate results on both trajectories
forever, indexed by instruction count. The first n+1 observations
occur at identical physical times, starting with observation 0 at
tick 1. Observation n+1 is strictly later on one trajectory.

In the timer variant choose any additional time t. The differing
site is exactly **physical +t**. A fixed detector reading site 0
is dark at every ordinary tick before t and reads the timing bit at
t. This bit also governs the duration of the chosen handoff. Either
polarity can be the delayed choice, depending on the underlying
marker at that site. The encoder uses the initial state, n, t and
the bit. It does not evaluate any future source instructions.

The timing signal is an input. No relation between t and the date
of handoff n is required. Both choices may light the detector after
t. The separate all-tick halt equivalence still uses the external
walker with unbounded transient computations on the current crop.
This is a programmable physical delay and a fixed timer readout.
It leaves autonomous control and a fixed halt detector open.

## Why the location is known in advance

Use the [stored program](../counter_stored/README.md) with an
odd number of labels. Append a single unreachable HALT if necessary.
This makes the packed label length even. The level L=max(2M+4,N)
is then even at every register total M.

On the canonical marker orbit let W be the pre-write span and
r=⌊log₂(W)/4⌋. The next r grows by one or two. Since r=2a+L+1
is odd for every offset a, it grows by exactly two at every step.
Let D(i) be the distance from the right edge to the rightmost change
of the single marker after 2ⁱ ticks in the moving frame. At visit n
the active ray is −D(r₀−1+2n). This identity uses no information
about intermediate instructions. A small initial choice of scale
ensures the required locations are inside the seed.

The [guard](../../../Rule30/CompassGrowthCounterDelayGuard.lean) inspects
the actual post-write suffix from the next required ray to the
right edge. Agreement with the canonical orbit permits the usual
short reload. A mismatch initiates a long fresh calibration that
works for arbitrary finite lower data. The rightmost discrepancy
in a moving suffix persists at the same ray under every tick by
the XOR update. Every ray above it stays identical.

* **Interior flip.** Toggle the site just below visit n's active
  ray. Earlier guards see no change. At handoff n the next active
  ray has crossed the changed site. For the common post-write
  span V the two reloads lie strictly on opposite sides of 256V.
  The ordinary walker returns while its counterpart is still away.
* **Timer.** Use the next active ray itself as the bit location.
  Keep the canonical suffix above it. Replace everything below it
  with blank cells except the distant occupied left endpoint.
  Translate the seed to put the bit at +t. There is enough space
  that [−t,t) is blank. The right boundary of this blank cone
  moves left one site per tick, carrying the bit unchanged until
  it reaches site 0. At handoff n the guard accepts exactly when
  the bit equals the canonical value at its location.

Both constructions use ordinary Rule 30 evolution without any
edits after initialization.

## Replay

```sh
lake build Rule30.CompassGrowthCounterTimerProgram
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_delay.py'
python3 -m research compass_growth_counter_delay 2
python3 -m research compass_growth_counter_delay 2 --time 7
```

The last command repeatedly decrements X, initially one. The fixed
detector emits `00000000` or `00000001` through tick 7. The first
three instructions occur at ticks 1, 70168600710 and 17703559520392.
Their gate outputs are 0, 1 and 1. At the third observation the
ordinary reload is 4493042597926914. The other row needs a fresh
calibration with an initial wait of 2^35407710474272 ticks.

Python evolves the exact upper suffix through the selected guard.
Its return period is bounded using the marker period and at most
one doubling per extra cell. Both the chosen delay position and
the ordinary timing bit are withheld from the decoder. The decoder
receives a measured span and a suffix query at each observation.
The long reload is reported as `Deferred(power=...)`. Subsequent
decisions on that branch are covered by the Lean proof. The tests
also construct full timer rows, evolve their entire first tick
and compare both decoder results against the clipped replay.
The marker calibrations are exponential in the packed program size,
so the physical tests use small one-label programs. The proofs
handle arbitrary finite programs and unbounded registers.

## Lean entry points

The common namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table`.

| Theorem | Guarantee |
|---|---|
| [Fast.Delay.Regular.constant and addressed](../../../Rule30/CompassGrowthCounterDelayAddress.lean) | Exact growth and future tap independent of the execution |
| [Fast.Delay.delayed](../../../Rule30/CompassGrowthCounterDelayTime.lean) | Opposite guard results and strict duration separation |
| [Stored.Delay.through](../../../Rule30/CompassGrowthCounterDelayStored.lean) | Identical reports, gates and successors through visit n |
| [Stored.Delay.difference](../../../Rule30/CompassGrowthCounterDelayInput.lean) | Binary encoding, same extent and exactly one differing site |
| [Stored.Delay.diverge](../../../Rule30/CompassGrowthCounterDelayClock.lean) | Different return status at the first divergent visit |
| [Stored.Delay.Pad.equivalent](../../../Rule30/CompassGrowthCounterDelayPad.lean) | Arbitrary original table and gated halt equivalence |
| [Fast.Timer.pulse](../../../Rule30/CompassGrowthCounterTimerPulse.lean) | Dark prefix and one-cell stationary raw readout |
| [Stored.Timer.observe and exact](../../../Rule30/CompassGrowthCounterTimerClock.lean) | Common stored-table interpreter on both shifted rows |
| [Stored.Timer.Pad.one_site, detector and equivalent](../../../Rule30/CompassGrowthCounterTimerProgram.lean) | Arbitrary original table, synchronized delay and gated halt equivalence |
