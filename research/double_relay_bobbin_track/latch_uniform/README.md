# Uniform deletion with launch zero preserved

The [general finite-listener obstruction](../latch_finite/README.md)
allows a sparse choice of retained indices and starts at the first
retained pulse. A second obstruction uses **only periodic deletions**.
Keep exactly the genuine launches at command indices

```
0, K, 2K, 3K, …
```

There is no change to the clock rate or time origin.

Fix the small [eight-appendant latch](../latch/README.md)
with `P = 010`. For **every** finite sequential listener and any minimum
stride, [Silence.uniform](../../../Rule30/DoubleRelayBobbinTrackLatchUniform.lean)
gives two equal-length inputs and one larger stride K. One input reaches
the recurring three-high alarm. The other never has such an alarm.

The listener has the same state before corresponding pulses in both
runs. It gives the same answer to whether it reported between each pair
of successive pulses, counting outputs even on quiet ticks. In contrast,
the [one-date cache](../latch_cache/README.md) reports on
every interval after the first in the alarm case and none of those
intervals on the other side.

The table is fixed. The two inputs and K may depend on the listener.
The theorem rules out one finite unary-time listener correct for all
such inputs and strides. It allows an observer designed for one agreed
stride or supplied with additional information. These two inputs are a
small latch experiment, separate from the universal compiler inputs.

## A numerical witness

Choose modulus 47. Start with two 320-letter binary words, otherwise
zero. Letter indices begin at zero. Their encoded literal queues have
2,560 symbols each. Retain launch zero and every 13,800th launch.

| High letter indices | Launch residues mod 47 | Queue at each positive retained command | Cache reports at retained indices |
| --- | --- | --- | --- |
| 151 | 0, 41, 41, … | `10000000` | 2, 3, 4, … |
| 23 and 128 | 0, 41, 41, … | `0000100000000100000010000000` | none |

This example checks one modular clock. The proof adapts the modulus
to the quiet transition of any finite machine.

## How the dates agree

For a proposed listener choose a common period p of its quiet dynamics,
including a flag for reports. The factorial of twice its state count
suffices. After the initial transient, equal gap residues modulo p give
identical state changes and report flags.

Let `S(j) = 2^(24j)`. Choose d positive so that `S(i+d) = S(i)` modulo p
for all i ≥ d. This is possible by finite repetition of powers. All
positive multiples of d then give the same residue. Let

```
A = 789502740778010491748937
k = A mod p
R = 2^(6+11n)  with  R > d(k+1).
```

Each input has length 5R. In the live input put highs at
`d, 2d, …, kd` and `2R`. In the alarm input put one high at `2R+d`.
All other letters are low.

1. Exactly `6+11n` halvings retain positions divisible by R, costing
   `T = 200(R−1)` commands on both sides. This leaves `00100` on the live
   side and `00000` on the alarm side. The former has period 184.
   The latter reaches the 40-command cycle after 200 further commands.
2. The depth gives `T+280 = 0 mod 920`. At all multiples of 920 from
   that point, the live queue is at offset 96 of its cycle, and the
   other queue is the phase-zero singleton. Their base-eight queue
   weights differ by exactly `14A`.
3. Changing logical letter j from zero to one adds `14 S(j)` to the
   initial queue weight. The two central highs cancel modulo p.
   The remaining difference is `14k S(d)` modulo p.
4. Choose K a sufficiently large multiple of 920 and 8d. For any
   positive retained command t, the rank multiplier `8^t` equals
   `S(d)` modulo p. Thus the difference in current ranks equals the
   difference in initial ranks modulo p. The Queue launch formula
   subtracts the initial rank, making the retained timestamps agree
   modulo p, including the original date zero.

The proof separates [initial weights](../../../Rule30/DoubleRelayBobbinTrackLatchFill.lean),
[halving](../../../Rule30/DoubleRelayBobbinTrackLatchPrelude.lean),
[cycle alignment](../../../Rule30/DoubleRelayBobbinTrackLatchAlignment.lean)
and [launch arithmetic](../../../Rule30/DoubleRelayBobbinTrackLatchStamp.lean).

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchUniform
python3 -m research double_relay_bobbin_track_latch_uniform
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_uniform.py
```

The replay steps the literal cyclic-tag queue and computes unrounded
launch dates from the rank identity. Tests compare this with independent
clock accumulation and check multiple moduli. The external moving
reader is still required for these events.
