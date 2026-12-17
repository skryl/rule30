# Reusable arithmetic after a live Compass zero

Import `Rule30.TwoReachRaceRelay` and open
`Rule30.Two.Reach.Race.Timed.Relay`. The first opening of
[the timed bank](../race_timing/README.md) works for every positive
delay. No restoration factor is needed for this single opening.
The carry and a true guard leave every lower ray available for
another instruction. `tile` packages this as a `Guarded.Tile`.

## A three-bank instruction

The initial row supplies a free bit q, two first-halt sources, a
Boolean table f and three independent base-four banks A, B, C.
Let E be first-halt coincidence in the supplied horizon, and let
P, Q, R be the bank capacities. All measurements use one uninterrupted orbit.

| Physical signal | Value |
| --- | --- |
| Packet decision h | f(q,E) |
| First subtraction | A′ + h = A + P u |
| Compass magnitude at observation i | i u |
| Pulse at the first arithmetic opening | 1 − u |
| Signed pair across that opening | 1 → u |
| Middle addition | B′ + Q v = B + 1 − u |
| Final subtraction | C′ + 1 − v = C + R z |
| Outgoing guarded bit | z |

There are 568 + 576 n Compass observations. Each u, v and z is a
single physical borrow or carry. In particular, u = h [A=0],
v = (1−u) [B+1=Q] and z = (1−v) [C=0]. The actual middle pulse
equals site 3 of the final Compass record. `Chain.Trace.lower`,
`middle`, `upper` and `pulse` prove the formulas from raw readings.

`Chain.finite` permits arbitrary data after the three banks and
preserves the requested prefix in both runs. It also allows a single
site inversion at the physical decision. `Chain.response` characterizes
its effects. A′ always changes. B′ changes exactly for A = 0, C′ exactly
for A = 0 and B maximal, and z exactly when C is also zero.

## Stationary recurrence

`Chain.tune` lengthens the last countdown and pads any remaining
drift to zero. Each return takes

    18704 + 7 turns + 142208 (first_count + last_count) + 700 (568 + 576 n)

ticks. `arithmetic` proves all observations at every return.
`steer_forever` takes XOR control, A = C = 0 and B maximal.
Inverting just the physical decision cell on any round changes
all three arithmetic outputs and every positive Compass observation
of every subsequent round. The input is ultimately periodic with a
blank right tail. `Chain.periodic` bounds the left transient and
period. The controller carries a single bit through each return.
The three bank inputs are reloaded each round, so this does not
provide general rewritable counters.

## Raw replay

```sh
lake build Rule30.TwoReachRaceRelay
python3 -m unittest discover -s tests -p test_two_reach_race_relay.py
```

The fast replay tests require `orbit_fast` and `preload_fast`. A pair
of 485,833-tick runs with A = 0, B = 63 and C = 21 gives (3,63,20)
without an edit and (0,0,21) after the edit. Both pass through the
same eight-bit continuation. The stationary check below takes longer.

```python
from research.double.live_grid.double_live_grid import Instruction, State
from research.two_reach.race.two_reach_race import Job
from research.two_reach.race_relay.two_reach_race_relay import build, replay

x = Job((Instruction("halt"),), State(0, 0, 0), 1)
w = build(x, x, 0, b=63, c=0, stationary=True)
assert w.ticks+w.pad == w.cells+2*w.pad == 1270308
for flip in (False, True):
    z = replay(w, 0, target="0100101110", flip=flip)
    assert z.outgoing == 1-int(flip)
```

The stationary check follows one whole return through the final
guard and ten continuation cells. The infinite statement is the
Lean recurrence theorem.
