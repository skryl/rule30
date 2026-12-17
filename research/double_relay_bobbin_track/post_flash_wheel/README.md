# Four recurring sockets inside the same westbound message

A four-cell guard followed by a live fifth site regenerates indefinitely
on the period-143 [Flare](../../compass_queue/flare/README.md) background. Each gate
can take over with **every cell east of the active bit unspecified**.
A single change to the active site complements the payload at all
future returns, even after an arbitrarily long autonomous flight.

## Local geometry

Call the active site j. Put the four guard bits in increasing position
order at j−4 through j−1. For i below j−4 use Flare bit
`phase + i − (j−4)`. The right continuation beyond j is arbitrary.

| Gate | Phase | Guard | Ticks to next | Sites west | Next bit |
|---|---:|---|---:|---:|---|
| A | 131 | 0110 | 1 | 1 | complement |
| B | 26 | 1110 | 4 | 2 | complement |
| C | 37 | 1100 | 3 | 1 | unchanged |
| D | 10 | 1110 | 18 | 9 | complement |

The next gate after D is A. A full turn takes 26 ticks, advances
13 sites west and inverts the bit. One local example beginning at
A with a zero gives `01100 → 11101 → 11000 → 11100 → 01101`.
Each transition holds on its own for both inputs and both possible
new eastern extensions at every tick. The proof keeps an eight-site
prefix, including one site in the background and two arbitrary sites
to the east at entry.

The [aperture theorem](../../../Rule30/DoubleRelayBobbinTrackPostFlashWheelRun.lean)
gives the four-cell form. `Socket.replace` allows a new bit accompanied
by a new eastern suffix at any gate. No changes are required in the
ordinary orbit. An external replacement is a diagnostic or interface
claim. It does not supply independent fresh bits on its own.

## Generated data

On the [Twin](../post_flash_twin/README.md)
installation, choose any natural m and let

* `j = 2−13m`
* `t = 465778+26m`
* `v = b XOR (m mod 2)`, where b is the generated singleton.

At site j the first pair of consecutive lows starts at tick t.
The very next four sockets on that orbit are

| Gate | Tick | Active site | Raw bit |
|---|---:|---:|---|
| A | t+1 | j+4 | v |
| B | t+2 | j+3 | complement of v |
| C | t+6 | j+1 | v |
| D | t+9 | j | v |

The A guard is a literal `0110` beginning at the receiver. Gate D
returns the payload to that same site. Invert only that cell at t+9
and compare the continuing orbit with the unchanged one. Every
subsequent D payload is complemented. This remains true if the
generated source head was independently inverted at the earlier
contact, tick 2776 and site 233702. The payload and the output
timing survive unbounded travel through the periodic field.
The common finite installation linking the two cyclic-tag tapes to
this relay still selects one generated command.

## Check

Lean namespace `Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel`.
The four steps and entry from the [Cut](../../compass_queue/flare_cut/README.md)
profiles are proved in [Wheel](../../../Rule30/DoubleRelayBobbinTrackPostFlashWheel.lean).
See [visit and rewrite](../../../Rule30/DoubleRelayBobbinTrackPostFlashWheelBridge.lean)
for the concrete recurrence and causal comparison.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostFlashWheelBridge
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash_wheel.py
python3 -m research double_relay_bobbin_track_post_flash_wheel --full
```

The full replay checks 32 complete turns on each of eight trajectories,
covering two inputs, both source contact choices, and the presence
or absence of a D change on turn 7. On unedited input 10 the A
sequence begins `010101010101`. Changing this D turns that prefix
into `010101011010`.
