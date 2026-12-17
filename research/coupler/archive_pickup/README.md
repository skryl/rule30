# A three-bit message at one fixed site

The [MARCH Triple](../../moving_reel/march_triple/README.md) orbit delivers all
three stored bits to **one stationary cell**. A detector retains the
last 87 samples of that cell, one per tick, starting from tick zero.
Its first match against a fixed set of eight words identifies the
entire triple. No timing input, probe movement or cell edit is needed.

## The transmission

Put the ordinary three-input installation at origin `26n` for any
nonnegative integer `n`. Its three input cells are at offsets
26, 29 and 32. The detector always samples site **−61**. The first
matching window begins at tick `130+52n` and is complete at
`216+52n`. While the word is being sent, at tick `197+52n` the
physical cell itself is the NOR of the three inputs.

| Inputs | 87-bit window, earliest tick in the low bit | Samples 66, 70, 78, 86 |
|---|---|---|
| 000 | `1c6b3ad53e91c0619d6aea` | 0010 |
| 100 | `2a68f75f4dd1c0619d6aea` | 1110 |
| 010 | `34a750d53e91c0619d6aea` | 0100 |
| 110 | `5f82275f4dd1c0619d6aea` | 1001 |
| 001 | `067750d53e91c0619d6aea` | 0110 |
| 101 | `1f82275f4dd1c0619d6aea` | 1000 |
| 011 | `6c7750d53e91c0619d6aea` | 0111 |
| 111 | `25cf275f4dd1c0619d6aea` | 1010 |

The four samples distinguish the answers once the window has been
identified. The full window guards against false starts. On a single
untranslated orbit the corresponding receivers are at sites
`−61−26n` for every `n` simultaneously. This version allows arbitrary
initial data beyond the 50-cell installation. For the translated
family with blank east, Lean also proves a positive stride in `n`
along which both exterior phases are fixed.

## Why there is no earlier match

* In the western field each KEEP pass moves the same pattern 13 cells
  west in 26 ticks. Given the candidate column, try each unmasked bit
  of its unknown eastern neighbour. Rule 30 determines each previous
  column to the west from two adjacent columns. Reconstructing 13
  columns forces a contradiction to the required motion for every
  branch of all eight words. The detector never has to perform this
  search.
* Within five passes of arrival, every possible earlier phase more
  than 60 ticks ahead of the correct window already disagrees with
  the first nine samples. Within 60 ticks no overlapping word is
  compatible with the true window.
* At arrival the four successive KEEP passes give the 87 bits
  directly, including the last nine bits from the fourth pass.

The proof covers the **first** match. It makes no assertion about
additional matches after delivery. Distance encodes a prepared travel
time. The result transfers the three live bits through arbitrarily
many KEEP passes. Reading the growing [age record](../archive/README.md)
and releasing a message on an unbounded program's halt are separate
open problems.

## Verification

| Lean modules | Result |
|---|---|
| [Pickup](../../../Rule30/CouplerArchivePickup.lean), [Screen](../../../Rule30/CouplerArchiveScreen.lean), [Exclusion](../../../Rule30/CouplerArchiveExclusion.lean) | Backward reconstruction and the eight exhaustive exclusions |
| [Band](../../../Rule30/CouplerArchiveBand.lean), [Voice](../../../Rule30/CouplerArchiveVoice.lean), [Near](../../../Rule30/CouplerArchiveNear.lean) | Western motion, exact answers and nearby phases |
| [First](../../../Rule30/CouplerArchiveFirst.lean), [Fixed](../../../Rule30/CouplerArchiveFixed.lean) | Earliest match, NOR, fixed site and exterior phases |

```sh
lake build Rule30.CouplerArchiveFixed
python3 -m research coupler_archive_pickup --fixed --age 256
python3 -m unittest discover -s tests -p 'test_coupler_archive_pickup.py'
```

The Python replay materializes the finite light cone needed for these
observations. At age 256 the eight AVX-512 runs all delivered their
own word first, from tick 13,442 through 13,528.
