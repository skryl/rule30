# Two active stop pins on a stationary Rule 30 gate

The [Dock clock](../bell110_clock/README.md) accepts a four-input
gate 17 ticks before each contact. In the gate's coordinates, all four inputs
are individual Rule 30 cells. The output controls a permanent alarm.

| Site | Input | Meaning |
|---|---|---|
| 1 | a | First stop request |
| 2 | b | Second stop request |
| 5 | c | First enable |
| 7 | e | Second enable |

Set cells 0 through 7 to the low bits of the integer
`16 + 2a + 4b + 32c + 128e`. The same western program accepts all 16
settings. The east beginning at site 8 is unrestricted.

At tick 17 the eight cells −9 through −2 are blank. The actual output at
site −1 is **D = (¬a) ∧ (¬b) ∧ c ∧ e**. Only input `0011` leaves the
clock intact. At tick 69,936 the next gate contains `00DD`. The station
keeps returning in that state until another input is applied.

When D = 0 the first alarm begins at tick 1,338. All later alarms occur
exactly 69,936 ticks apart. When D = 1 the alarm never occurs. Either of
the [short tests](../bell110_clock/README.md) works at every
ordinary tick, including the first 17 ticks.

* [Gate](../../../Rule30/ForwardLoomBraidBell110DockGate.lean) checks the entire
  table and its western continuation.
* [Station](../../../Rule30/ForwardLoomBraidBell110DockStation.lean) proves the
  return, the common ultimately periodic background and exact detection.
* [Trip](../../../Rule30/ForwardLoomBraidBell110DockTrip.lean) handles one diagnostic
  change at an arbitrary later gate, including vertical matches that
  straddle the change. Raising either stop wire on an intact clock
  permanently changes the output. The first alarm still starts exactly
  1,338 ticks after that contact.

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_braid_bell110_gate 3 --pins 0011
python3 -m research forward_loom_braid_bell110_gate 3 --pins 1011
python3 -m research forward_loom_braid_bell110_gate 3 --stop 1 2
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_bell110_gate.py'
```

The first two commands after the build use just one initial row each.
The third flips site 2 once on lap 1. The stop wires normally return low.
Connecting them to an independent, unbounded computation remains open.
