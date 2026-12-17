# Two independent bits return in order

The only input sites are +209 and +219, carrying a and b. Both values
survive any prescribed number of 780-tick waits. The same western
commands deliver **a first and b second** to the moving pin. All four
pairs 00, 01, 10 and 11 work on ordinary Rule 30 orbits. Each pickup
includes the complete twenty-cell phase-one register.

This changes the [two-input OR circuit](../east_dual/README.md). The new
initial position for b preserves it in all four cases. A different
second release retrieves b independently of the first pickup.

There is room for two pending bits here. Both are present at
initialization. No general sequence of new writes, unbounded queue,
stationary halt alarm or universality proof follows.

## Two observations of one orbit

For any integer m ≥ 0 the initial support and all future instructions
can be chosen before setting the two input sites. Every cell at +638
or farther east is unrestricted.

| Event | Tick | Site | Bit |
| --- | ---: | ---: | --- |
| First restored pin | 2730 + 780m | −1261 − 360m | a |
| Pending data at that same tick | 2730 + 780m | −708 − 360m | b |
| Common returning signal | 4212 + 780m | −1832 − 360m | b |
| Second restored pin | 4485 + 780m | −2071 − 360m | b |

The two pins lie 45 blocks apart. At the first pickup, fixing a
makes the 553 cells starting at the register's western edge identical
across the two choices of b. The pending data is physically visible
553 sites east of the pin.

At the returning signal, the entire certified 180-cell segment depends
only on b. Its first 124 cells are common. Its next cell is b. In a
separate diagnostic run, inverting just this cell reverses the second
pin 273 ticks later, preserving the complete phase-one packet and
every unread command. No edit is used for either ordinary pickup.

## Why the same release works for all four pairs

The initial 165 turns of 13 ticks produce four distinct 640-cell
states. Another twenty turns restore each entire state, allowing
three such cycles per added wait. The common 45-turn first release
reads a. Its four outputs have different eastern continuations.

During search the four continuations were grouped into two pairs by
the already emitted a. For each pair the search tracked how far west
the first possible difference from b could advance. When choosing
a new 19-cell command it extended the shared word one site at a time,
rejecting choices that lost too much distance for either pair. This
brought both signals into the same receiving window. Lean checks
the resulting concrete common command sequence directly. The proof
requires no hypothesis about the search heuristic.

The second release uses 114 turns to form the common signal, followed
by 21 turns to restore the register. From there any [Carry policy](../pitch_carry/README.md)
can run. An eventually periodic policy gives an ultimately periodic
western background. Under the fixed policy (1,0) every later slot
presents b again.

## Proof and replay

The namespace is `Rule30.DrumEast.Fifo`.

- [Store](../../../Rule30/DrumEastFifoStore.lean) proves the four-state rotation,
  arbitrary delay and complete first register.
- [Shared release](../../../Rule30/DrumEastTwin.lean) checks the 135 western
  commands. [Pulse](../../../Rule30/DrumEastFifoPulse.lean) checks convergence
  and transfer for both possible values of the intervention.
- [Orbit](../../../Rule30/DrumEastFifoRun.lean) proves `inputs`, `only`,
  `exterior`, `pins` and `live`.
- [Coordinates](../../../Rule30/DrumEastFifo.lean) proves `pending`,
  `stillHidden`, `launch`, `causal`, `periodic` and `repeated`.

```sh
make orbit_fast
python -m research drum_east_fifo --delay 1 --slots 2
python -m unittest discover -s tests -p test_drum_east_fifo.py -v
```

The replay checks every command, the entire stored state at each
twenty-turn checkpoint, both payloads, the returning signal and
subsequent packets. Each input gets an ordinary orbit and a separate
single-site intervention.
