# Thirteen distinct eastbound arrivals

The [moving sixteen-state register](../holly_sixteen/README.md) can now send a pulse an arbitrary distance east on the same period-101 lane used by the stationary returns. The fixed 24-site patch `0x70a566`, least significant bit first, converts the 400-site launch into thirteen different timings. Each possible initial phase produces a guaranteed arrival. Three pairs share timings, leaving **thirteen distinguishable symbols** on this channel.

| Delay index | Register phases |
| --- | --- |
| 0 | 15 |
| 2 | 6 |
| 4 | 3 |
| 6 | 14 |
| 7 | 13 |
| 8 | 11 |
| 9 | 4 |
| 10 | 0 |
| 11 | 2, 8 |
| 12 | 7, 9 |
| 13 | 10, 12 |
| 14 | 1 |
| 15 | 5 |

Read the phase at launch, after any requested advance of the moving register. For a route of length parameter `n ≥ 80` following `m` register spins, sample the following points with `k = 0, 1, …`.

```
tick = 16m + 1458 + 10n + 9k
site = −7m + n − 736 + 11k
```

All samples before the listed index are high. At that index the sample is low. Increasing `n` by one moves each corresponding sample one site east and ten ticks later. These probes follow a schedule. The sequence of probes is **an external readout**. No stationary oscillator or halt signal follows from this measurement alone.

## What can connect to a receiver?

[Prime](../../../Rule30/HiddenTileHollySixteenPrime.lean) certifies the common patch, the entry states and the map from sixteen phases down to thirteen symbols. [Pass](../../../Rule30/HiddenTileHollySixteenPass.lean) proves the lane motion for every distance. It supplies more than the sampled result. A receiver gets the two required stock cells up to contact and a certified prefix of `2k+2` cells at contact. The western data outside the required lane are free. This is the input contract for the [receiver search](../holly_receiver/README.md).

The remaining task is to recover distinct register states under a shared control and return them to fixed sites. The [nine-state return](../holly_nine_return/README.md) already closes that loop at smaller capacity.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_pass --distance 101 --steps 9
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_pass.py
```
