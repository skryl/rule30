# The Binary queue moves past every fixed receiver

Can we hold the read head still, or have it revisit the same
finite set of cells? The direct data taps of this particular
[Binary encoding](../../../Rule30/CompassQueueBinary.lean) must eventually
move to the right of **every** fixed site on any periodic left
background. The last data tap escapes as well, even on a growing
tape. This places a limit on direct wiring in this design. It
leaves open a stationary copy, a returning signal with variable
delay, and a different encoding.

## The first five reads

In the [0110 experiment](../../watch_head_canal/chime/README.md), the oscillator
stays at site 0 while the tape moves east. Each tap is a diagonal
line of slope one in sites per tick. Consuming a head changes
which line carries the next head.

| Command | Tick | Decoded tape | Addresses in queue order | Raw bits |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | 1 | 33 | 1 |
| 1 | 170 | 0110 | 201, 200, 198, 195 | 0110 |
| 2 | 182 | 110 | 212, 210, 207 | 110 |
| 3 | 190 | 10 | 218, 215 | 10 |
| 4 | 206 | 0 | 231 | 1 |

The tape empties at tick 302. The final read illustrates why one
can't treat a raw high as a logical one on every command. The
Binary parser also uses its calibration and the surrounding band.
The theorem below covers arbitrary lengths and arbitrarily late
commands. It makes no assumption of monotonic motion between
successive launches.

## Why the leftward change of ray cannot keep up

Let the strobe period be P and the initial age E. Write b for
a cutoff with x(i + p) = x(i) for every i ≤ b and some p > 0.
The cutoff can be any finite distance to the west.

1. Tap r is the rightmost difference between the initial row and
   the row after T = P · 2^r ticks shifted back by T sites. At
   index i this comparison uses only the initial cells i through
   i + 2T. If i + 2T ≤ b, the comparison is identical one period
   to the right. A rightmost difference is therefore impossible
   there. Thus tap(r) > b − 2T.
2. At command k, after n strobes and with m symbols, the Binary
   age E + n is 2^k · (2 · body + 5). Even an all-zero tape has
   body ≥ 2^m − 1. Hence E + n ≥ 2 · 2^(k+m) + 3 · 2^k.
3. The data use ranks k+1 through k+m. Add the actual displacement
   P · n to each tap. Every resulting site obeys

   **position > b − P · E + 3 · P · 2^k.**

The right side grows without bound even for a machine that keeps
returning to the same logical state. This argument includes a
constant background as period one.

## What a stationary clock can hear

Fix any delay W and receiver ending at site z. Eventually every
launch has all its direct data sites farther right than z + W.
Even changing all those sites at that instant cannot affect the
receiver for W ticks. This follows from Rule 30's light cone.
Earlier signals, redundant encodings and longer return journeys
fall outside the comparison. Phase alignment can still help a
receiver decide **when** to accept such a signal.

[Lean proof](../../../Rule30/CompassQueueBinaryDrift.lean) uses
`rightmost`, `reserve`, `envelope`, `escape`, `endpoints` for
actual cyclic tag trajectories and `delay` for the causal claim.

```sh
lake build Rule30.CompassQueueBinaryDrift
python -m unittest discover -s tests -p test_compass_queue_binary_drift.py -v
```
