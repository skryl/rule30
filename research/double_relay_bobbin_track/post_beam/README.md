# Public westward flights and a persistent response to head erasure

A single inversion of any original Penta head activates two adjacent
columns in every sufficiently late public zero window on that same
trajectory. A stream of unconditional low writes to selected head sites
gives a stronger result. On the five-appendant [Pulse](../../penta/tempo/README.md)
program, arbitrarily many missed writes and missed windows are allowed
provided each service remains cofinal. Every sufficiently late receiver
window then detects a change exactly in the halting case.

There are two separate clocks. The receiver needs only public sizes,
a window index, a requested distance and a copy number. The writes use
the original head dates and sites. Those dates [encode the whole
queue](../../penta/path/README.md). The result is a causal intervention test on a
finite seed. Writing a cell still requires external action. Each
receiver stays put during one window and moves between windows.
This leaves autonomous universality and a stationary receiver open.

## Public readings on the unperturbed orbit

Write Q for a positive moving period on the nonnegative rays, with
ray a denoting site t+a at tick t. Assume a leftmost initial high at
zero and Q ≥ 2. For a public bit b, distance d and copy number k use

```text
W = 4 Q + 2 d + 6
T = 1 + Q b + Q 2^W k
A = T − 2 Q − 2
X = A − d
```

For every j from 0 through d the four sites starting at A−j−1 at tick
T+j read 0bb0. This is a physical westward flight. At X, the first high
at or after T arrives at T+d for b=1 and T+d+2Q for b=0. For d≥1 its
vertical four-bit word starting one tick earlier is 0110. If the bit at A
is changed at launch, retaining just the 2d cells strictly west of it,
the new value appears at X after d ticks even with arbitrary new eastern
material.

The proof extends the moving period by one western ray per doubling.
This repeats the early left edge from tick 1+Qb over the width needed
for the flight. An extra high initially placed at ray −s for 1≤s≤2Q
advances the first high of the idle window by exactly s ticks.

## The causal test

In the b=0 window, sites X−1 and X both remain low through T+d+2Q−1.
Equivalently, a whole interval of sites is low at T. Its rays have
depth 3 through 4Q+2d+2. If a change has its easternmost difference
at any one of those rays at any time up to T, its leading difference
is still there at T. Two-column silence is now impossible.

For the literal Penta row take Q equal to
`Penta.Path.quantum c w i` for rank i. Every public window has the
public value b at that rank's actual head ray. Neither window by itself
identifies the head. The rank's physical head depth is strictly between
3i+5 and 2Q. The original reading is past for

```text
k ≥ 2^(3 (|w| + i M) + 3)
```

where M is the largest appendant length. Thus an inversion at the
actual head triggers a frozen idle window whichever bit the command
originally carried.

## Cumulative clearing on one trajectory

At each selected original head appointment force the site low,
regardless of its current value. Continue Rule 30 on the resulting
row. The first selected original high by rank makes a permanent
difference along its ray. All shallower selected sites are untouched
lows and later ranks use deeper rays. For d≤6Q, a public idle window
starting at T above receives no further writes during its observation
interval. Earlier ranks have already passed. All deeper appointments
are 1 modulo 8Q, just like T. This lets the two-column argument work
even while interventions continue without a final date.

For the family of scans indexed by j, d and copy n, use rank i=j+d
and k equal to the bound above plus n. The rank increment makes every
distance legal. In the namespace
`Rule30.DoubleRelay.Bobbin.Track.Post.Beam` the principal results are

| Module suffix | Statements |
| --- | --- |
| [Beam](../../../Rule30/DoubleRelayBobbinTrackPostBeam.lean) | `scene`, `first`, `recorded` |
| [Flight](../../../Rule30/DoubleRelayBobbinTrackPostBeamFlight.lean) | `flight`, `receive`, `switch` |
| [Switch](../../../Rule30/DoubleRelayBobbinTrackPostBeamSwitch.lean) | `quiet_base`, `activate`, `seed` |
| [Path](../../../Rule30/DoubleRelayBobbinTrackPostBeamPath.lean) | `voltage`, `later`, `fired` |
| [Gate](../../../Rule30/DoubleRelayBobbinTrackPostBeamGate.lean) | `undisturbed`, `persists`, `Pause.equiv` |
| [Mask](../../../Rule30/DoubleRelayBobbinTrackPostBeamMask.lean) | `chooses`, `clear_run`, `ripple` |
| [Latch](../../../Rule30/DoubleRelayBobbinTrackPostBeamLatch.lean) | `pause`, `latched`, `sound` |
| [Pulse](../../../Rule30/DoubleRelayBobbinTrackPostBeamPulse.lean) | `permanent`, `retry`, `untouched` |

The [Python replay](double_relay_bobbin_track_post_beam.py) and five
[tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_post_beam.py) evolve
small orbits directly, including multiple writes before later copies.
The full Penta scale is covered by Lean.
