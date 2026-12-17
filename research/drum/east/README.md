# An independent eastern bit reaches the moving pin

Four Rule 30 rows share **every initial site below +209**, including
the entire ordinary phase packet. Farther east they carry four phases
of a separate counter. The same western commands let it run for any
chosen number of cycles and then return one of its bits to the exact
moving pin used by [Tern](../../penta/tern/README.md). No intervention is required.

This is a physical crossing from the east. The receiver checks a
single pin. A valid packet for the next instruction at that pin, a
second transfer and arbitrary streams remain open.

## Waiting and crossing

Let n be the number of waits. Each wait takes 65 ticks and moves
the register 30 sites west. At each wait boundary k, the familiar
20 cells beginning at −12−30k show phase one and a low input pin.
A [524-cell invariant](../../../Rule30/DrumEastTable.lean) shows that the
eastern counter advances from c to c+1 modulo four, independently of
the exterior. All four states agree on the first 221 of these cells.
The two probes at 209−30k and 506−30k give the complemented low and
high bits of the counter.

The [release](../../../Rule30/DrumEastRelease.lean) uses the same 787-cell
western word in all four cases. Its output is the low bit of c+n,
where c was the starting state.

| Event | Tick | Site |
| --- | --- | --- |
| End of waiting | 65n | Packet begins at −30n |
| Generated one-cell source | 65n+153 | 140−30n |
| Single-cell landing | 65n+546 | −253−30n |

The second and third events lie 393 ticks and 393 cells apart. For
n = 3r the landing is exactly block 5r+14 at site −1−18(5r+14).
At n = 0 an initial difference beginning at +209 controls site −253
at tick 546. The first 209 sites to the right of the packet origin
are common at initialization.

## Why the return is causal

At launch the relevant cone contains 786 equal cells followed by
the one differing source cell. The two corresponding landings differ.
At any intermediate tick, the entire part of the cone strictly west
of its rightmost cell still agrees. Consequently inverting that one
cell at any tick along the ray reverses the endpoint. [Lean proves
this for every intermediate tick](../../../Rule30/DrumEastRun.lean).

The eastern phases are prepared in advance, separately from the front
packet. Their motion is autonomous. The release time is selected by
the western preparation. No arbitrary tag data or halt decision has
been connected to this memory.

## Replay

```sh
make orbit_fast
python -m research drum_east --waits 0 --exhaustive
python -m research drum_east --waits 3 --exhaustive
python -m unittest discover -s tests -p test_drum_east.py -v
```

The exhaustive option runs 393 separate single-site interventions.
The test suite also checks all four phases with periodic exterior cells
and compares the accelerated runner with scalar evolution.
