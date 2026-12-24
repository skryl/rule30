# What prevents uniform spacing?

The [literal tape](PrimeSwitchMarkerTape.md) uses increasingly long waits.
A first packet can write the next destination early. This happens at
**every uniform spacing allowed by the four-tick packet proof**.

## Parallel operations

Use a delay `d` divisible by four, with `d ≥ 4`. Put the first pair
`(1,1)` at offsets `2d−1,2d` and the second pair `(a,b)` at
`4d−1,4d`, with the same three correction bits per pair as before.

The first five-cell packet is `11011`. Starting at its data cell,
it contains its own travelling control `1101`. That control already
sees the second packet while the original control is still en route
to the first. Consequently at tick `d` the two visible words are

| Starting offset in the moving frame | Restored control |
| ---: | :--- |
| 0 | 1 |
| 2d | b XOR (NOT a) |

The first write works. When `a = 0`, the second destination has changed
before the second operation starts. This breaks the invariant that
unread inputs retain their literal values. It does not rule out decoding
the parallel updates differently.

## An unrestricted raw strip

Suppose a delay of `d > 0` must restore `m` arbitrary adjacent cells
on their original eastward rays, keeping both exteriors fixed. Then
`m ≤ 2d`, independently of the controller. To see this, put a 1 at
the eastern end of the strip followed to the west by `2d` zeros.
That 1 propagates west at unit speed while the ray beginning `2d`
positions farther west travels east. They meet at tick `d`, so the
cell initially holding a 0 on that ray now reads 1. The full causal
cone of the reading lies inside the strip.

This bound is linear. The much longer power-of-two waits in the
construction are sufficient delays. A restricted set of encoded words
can evade the raw strip hypothesis.

[Marker.simultaneous, Marker.equalSpacingFails and Marker.lowerBound](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerInterference.lean)
prove both statements. The [regression](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_marker_interference.py)
checks all input choices at four spacings and the raw witness at five
delays with three offsets each.

```sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_marker_interference
```
