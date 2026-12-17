# Two flags reach a stationary tag observer at unit speed

[Cable](../../../Rule30/TrackCableResult.lean) takes the [Ray](../ray/README.md)
sweeps all the way west to site zero. Each arrival supplies just two
flags. A row of stationary auxiliary cells can then follow all commands
and bring a stop pulse back to zero. The messages travel at most one
lab site per Rule 30 generation. This removes the fast eastbound
return in [Mesh](../mesh/README.md).

**The channel is external.** The raw orbit supplies the sampled
bits. The occupancy flags, sweep processing, division by eight,
reflections and reporting belong to an auxiliary machine. A station
at site zero can observe a stop on that machine. The Rule 30 bit at
zero has no proved halt property.

## Sender

Start with the adjacent pair at lab sites zero and one. Pre-evolve
to the same initial age A as [Needle](../needle/README.md). Install this
finite row with blank tails. Its tip starts at b = A + 1. As in
[Station](../station/README.md), mark the depths of the first 3n
reference ranks for an n-bit input. No future date is used.

On each generation t start a sweep at the moving eastern tip.
After m generations its two raw samples are the cells at
b + t − m and its western neighbor. Read the eastern cell first.
A high passes the sweep. On a low, fix two flags and continue
west without further edits.

* **High** means the number of occupied depths already passed is
  divisible by three. A trit carried by the sweep suffices.
* **Fresh** means the interruption occurred at a previously
  unoccupied depth. Set the occupancy bit at that depth.

These flags need no running minimum. The [pair laws](../../../Rule30/TrackCablePair.lean)
give the two adjacent tests and the occupancy update. Each occupied
mark moves east with its depth at one site per generation. Each sweep
moves west at one site per generation. The [flight bound](../../../Rule30/TrackCableLine.lean)
ensures the first interruption occurs before passing zero.

The two flags arrive at zero at b + 2t, even when the scan ended
much earlier. No later sweep can catch up. The
[receipt theorem](../../../Rule30/TrackCableRead.lean) fixes the arrival date
and both values from the physical samples and latches.

## Stationary receiver

Initially the receiver at zero gets every packet. It uses the first
one for initialization. Each command consumes the next packet arriving
at its current station.

1. A high chooses this very packet. On a low, let two more packets
   arrive and choose the latter.
2. Send the chosen packet and next control state one site west.
   Leave behind a permanent divider that subsequently forwards
   every eighth incoming packet. Its counter has eight states.
3. At the new station, a deletion without append reports exactly
   when the chosen packet is fresh. Otherwise listen for the next
   command.
4. For an append, start a slow signal now and feed the first two
   fresh packets to the [reflection timer](../pointer/README.md), including
   the current packet if fresh. Listen for the next command after
   the final reflection.

The stop message travels back east through the dividers at one site
per generation. The cells use independent channels for taps, timer
motions and reporting. Signals can pass without interfering.

### Why the flags suffice

At absolute age s, let j be the number of factors of two in s. The
[current sweep](../../../Rule30/TrackCableCount.lean) passes exactly j occupied
depths before its first low. A fresh packet occurs exactly when s is
a power of two.

At command k, put F = 8^k. Packets arriving at site −k have ages
divisible by F. If the command starts at age C, the next packet is
at C + F. Its j is 3k+3 for a high head and 3k+1 for a low.
The flag therefore gives the head itself. The chosen packet always
has j = 3k+3. [Dividing by eight](../../../Rule30/TrackCableDivide.lean)
on that packet selects exactly the proper cadence for site −k−1.

A positive write's first two fresh packets at ages R and 2R both
survive all dividers. They arrive 2R generations apart. The mirror
is therefore at distance 2R. For appendant body B, the
[return](../../../Rule30/TrackCableTimer.lean) takes 2B·R generations, the
required duration at two generations per input packet. No signal
has to catch a moving eastern station.

## Scope

Lean proves the event protocol for every cyclic program on a
nonempty tape. For the fixed eight-rule interpreter, every halting
two-counter input gives exactly one auxiliary output time. Every
nonhalting input gives none.

The proof represents a divider's input by its stream of arrival
times. The replay implements division by a counter modulo eight.
Lean does not verify the Python implementation or a complete local
transition table for the combined auxiliary machine. Its size per
site is bounded for a fixed table, but its number of sites can grow.

## Replay

```sh
make orbit_fast
python -m research track_cable
python -m research track_cable --literal --until 500
python -m unittest discover -s tests -p 'test_track_cable.py'
lake build Rule30.TrackCableResult
```

Literal mode advances each completed packet one site per generation.
The default simulator skips these straight copies. The tests compare
both on short inputs. Scalar and accelerated Rule 30 replays agree
through 66,000 generations for cyclic rules `0` and `10`.

| Tape | First generated bit at site −2 | Stop launch | Stop at site zero |
| --- | --- | --- | --- |
| 01 | High at 5070 | Site −5 at 65489 | 65494 |
| 11 | Low at 39628 | None through 66000 | None through 66000 |

All times in the table are raw generations. The local receiver rule
receives no position, timestamp, rank, or distance to a future mirror.
The direct source simulation in the harness checks the event trace.
