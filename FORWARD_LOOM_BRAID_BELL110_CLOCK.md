# A stationary missing high for Bell110 Dock

[The dock](FORWARD_LOOM_BRAID_BELL110_DOCK.md) has a second observation site
where **every ordinary Rule 30 tick** is accounted for. No motion of the
detector is required. The sensor is at **−878**, with period 69,936. Its
polarity is opposite to the six-tick read at site −6.

* With D = 1, the sensor follows a fixed repeating reference trace forever.
* With D = 0, exactly one high is missing on each lap, at tick
  **1331 + 69,936 k**. Every other sample is identical to the reference.

The western control and the eight blank cells are common. Only the initial
bit at −1 changes. Everything at sites 0 and higher can be arbitrary.
No edits are made in either run. A separate diagnostic experiment changes
D from 1 to 0 at one later contact. The first missing high occurs exactly
1,331 ticks after that change. No earlier sample changes.

[Echo](Rule30/ForwardLoomBraidBell110DockEcho.lean) extends the Holly clock
argument to the longer flight. The receiver sends D = 0 to Holly value 4
and D = 1 to value 7. Only value 4 removes a high from the passing clock.
[Clock](Rule30/ForwardLoomBraidBell110DockClock.lean) covers the launch,
passage, landing and return. [Break](Rule30/ForwardLoomBraidBell110DockBreak.lean)
covers the diagnostic change, including words spanning the contact.

## A 13-tick candidate

The literal **0111101010000** at the same site, in chronological order,
starts ten ticks before the missing high. In a complete cyclic replay the
word starts at 1321 + 69,936 k when D = 0 and is absent when D = 1.
A literal detector needs only a 13-sample window.

[Word](Rule30/ForwardLoomBraidBell110DockWord.lean) reduces this literal test
to one finite condition, absence of the word at all 69,936 possible starts
in the reference cycle. It proves the altered-window cases directly.
The [raw checker](forward_loom_braid_bell110_clock.py) verifies absence in
simulation, including the twelve starts that cross the return. It extends
the initial western prefix far enough for the full light cone.
The Lean proof of the exact reference comparison is unconditional.
The additional short-word claim still uses the finite replay.

```sh
make orbit_fast preload_fast
python3 forward_loom_braid_bell110_clock.py 2 --bit 0
python3 forward_loom_braid_bell110_clock.py 2 --bit 1
python3 forward_loom_braid_bell110_clock.py 3 --bit 1 --flip 1
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_bell110_clock.py'
```

The input bit controls a finite feedback loop. The experiment supplies
no unbounded computation that writes this bit upon halting.
