# One stored word generates the next on the same site

[Horn](../scan_horn/README.md) with `b=1` takes the actual tape
`0001 0a(!a)0 (0010)^(p+q)`. The two choices of `a` run on one
western control for each pair of lengths. After generating `a000`,
the machine consumes that stored word at the head. Its first bit
produces a new `0100` if high and no word if low. The old word and the
second emission use **the same physical site +7** at different times.
Either contact can be set independently to zero or one. Ordinary
evolution needs no assignments.

## A concrete causal experiment

Take `p=1, q=0, a=1`. Two single-cell changes give the following trajectory.

| Tick | Site | Event |
|---:|---:|---|
| 98,296 | +5 | `1000` is stored behind two live `0010` blocks |
| 110,583 | +7 | Clear the high bit to make the pending word `0000` |
| 159,731 | +7 | The low bit returns on the same site |
| 196,592 | +5 | The actual head now reads `0000` |
| 208,879 | +7 | There is no emission. Raising this cell supplies `0100` |
| 344,036 | +3 | The new `0100` reaches the head |
| 393,184 | +0 | Its successor `1000` reaches the head |

On this same initial row the following diagnostics isolate both links.

| First assignment u | Second assignment v | Sites actually changed | Head at 196,592 | First alarm starts |
|---:|---:|---|---|---|
| 1 | 1 | None | 1000 | Never |
| 0 | 0 | +7 at 110,583 | 0000 | 344,988 |
| 1 | 0 | +7 at 208,879 | 1000 | 344,988 |
| 0 | 1 | +7 at both times | 0000 | Never |

The second write is a **presence bit**. A low value means no append.
A high value contributes the literal four-bit appendant `0100`.
The first write has four bits in both cases. The physical high bit
on +7, the +5 head bit, and the +3 returned bit all have the same
polarity.

## Exact FIFO positions

Write `n=p+q`. One source step takes 12,287 ticks. Visits are four
steps apart. At the two contacts the partly processed source tapes are

```
step 9             010 (0010)^n a000
step 4(n+3)+1      000 (0000)^(n+1) [0100 if u else empty]
```

At the first contact one may replace `a000` by `u000`. At visit `n+3`
the physical head bit on +5 equals `u`. One ordinary source step later,
the second contact at +7 holds that bit again. One may independently
keep or change the resulting emission to the one selected by `v`.
The two unmodified prefixes have lengths `3+4n` and `3+4(n+1)`.
[The source calculation](../../../Rule30/CyclicScanHornRefeedSource.lean)
uses the actual next operation including the rotation of the rule phase.

The ten sites starting at zero hold `1100000001` or `1100000101` in
order of increasing site. [The landing proof](../../../Rule30/CyclicScanHornRefeedLand.lean)
fixes two extra cells beyond the usual short return. Consequently
[writing either value](../../../Rule30/CyclicScanHornRefeedPort.lean) keeps
the full unread western supply and needs no eastern boundary condition.
This contract holds again at each intervening quarter visit.

[The physical write proof](../../../Rule30/CyclicScanHornRefeedWrite.lean) covers
both inputs, both assignments and all lengths. The two diagnostic
assignments act after the respective source steps. Choosing `u=v=a`
gives exactly [ordinary Rule 30 at every site and tick](../../../Rule30/CyclicScanHornRefeedFlow.lean).
[Every four-bit head and occupancy flag](../../../Rule30/CyclicScanHornRefeedHead.lean)
is read on the trajectory. At visit `2n+5+k` site +7 holds `v` for all
`k≥0`. For a high value, +3 and +0 alternate between the heads `0100`
and `1000`. The low value leaves the source empty.

[The complete sensor trace](../../../Rule30/CyclicScanHornRefeedSound.lean)
equals the ordinary trace for `a=v`, even across both changes. The fixed
word on site −869 and the fixed spatial detector both start exactly at
`49148 j + 952` for `j≥2n+5` when `v=0`, and never for `v=1`.
[Reentry and verdict](../../../Rule30/CyclicScanHornRefeedCycle.lean) are
independent of any observer's clock.

The delay lengths still enter the common western program. All intervening
live blocks are `0010`. This gives one generated dependency with unbounded
separation and a subsequent alternating cycle. It does not give general
independently writable queue storage.

## Replay

```sh
make orbit_fast preload_fast
python3 -B -m research cyclic_scan_horn_refeed 1 0 1
python3 -B -m research cyclic_scan_horn_refeed 1 0 101
python3 -B -m unittest discover -s tests -p test_cyclic_scan_horn_refeed.py
lake build Rule30.CyclicScanHornRefeedCycle
```

The last argument is the original bit alone or the three bits `auv`.
The replay samples the full sensor column and every contact from a single
light cone. It checks all spatial anchors within the replay interval.
The Lean proof also rules out spatial matches between anchors and covers
the unrestricted future.
