# From generated scans through Braid Relay to an all-time detector

[Relay](../../forward_loom_braid/relay/README.md) can take its stored operand directly
from [a generated scan](../scan_echo/README.md). A finite installation admits
any number of Relay rounds, followed by [Meter](../../watch_head_canal/meter/README.md).
The theorem covers **every detector tick from the initial row**. One branch
signals once for the first time at an exact date. The other remains quiet
forever. Both use the same periodic exteriors. No warmup filter, precomputed
verdict or simulator action is needed.

There are two optional stages between the scan and Relay. **Duet** writes
two independently selectable bits at the same site with a reset between
them. **Bus** takes a raw input into any of Braid's 16 Boolean gates. All
three stages accept a live eastern bit at site j, a low at j−1 and completely
arbitrary material east of j. Each leaves a fully prescribable continuation
to the west.

## A concrete orbit

```sh
make orbit_fast hidden_tile_pin
python3 -m research cyclic_scan_hub 1
python3 -m research cyclic_scan_hub 0
python3 -m research cyclic_scan_hub 1 --edit early1
python3 -m research cyclic_scan_hub 1 --edit late1
python3 -m research cyclic_scan_hub 1 --edit early1 --edit late1
python3 -m unittest discover -s tests -p test_cyclic_scan_hub.py
lake build Rule30.CyclicScanHubCode
```

The first two examples have identical western material. Only the real
record of the eastern scan changes. The default hardware uses pins 101,
one XOR gate with a high pin, then NOR and KEEP with low pins. For input
1 the observed cells are

| Tick | Site | Observation |
|---:|---:|---|
| 14510 | 143397 | Raw scan output 1 |
| 14510–14519 | 143390 | 0010111100 |
| 14519–14528 | 143383 | 0001001100 |
| 14528–14537 | 143376 | 0010111101 |
| 14549 | 143366 | Braid writes 0 |
| 14553 | 143362 | Relay input 0 |
| 14565 | 143344 | Saved 0 at +13, pin 0 at +0, cleared latch at +8 |
| 14582 | 143346 | NOR result 1 |
| 14594 | 143328 | Saved 1 at +13, pin 0 at +0, cleared latch at +8 |
| 14611 | 143330 | KEEP result 1 |
| 14615 | 143326 | Coupler receives 0 |
| 465530 | 5 | Actual zero command, followed by queue 10, then 0, then empty |
| 465603 | −26 | First consecutive low pair ends |

Input 0 leaves the normal alternating queue of 1 and 11 active forever.
Changing either the first or second write at 143383 also silences the
alarm. Changing both restores it. The optional edits are interventions
for testing causality. The ordinary rows have no edits. The executable
samples every tick through the last possible first report, then compares
the observed commands and gate values with the formulas.

## Duet stores two bits at the same coordinate

Put the 16-bit integer `24652 + 128 B`, low digit first, at j−16 through
j−1. The pin B is at j−9 and the independent input E is at j. At j−7 the
ten consecutive cells in time are

| E | B | t = 0 through 9 |
|---|---|---|
| 0 | 0 | 0001001100 |
| 0 | 1 | 0010111101 |
| 1 | 0 | 0001001101 |
| 1 | 1 | 0010111100 |

The site starts at 00, holds B at tick 2, resets to 110 at ticks 6–8,
then holds E XOR B at tick 9. Every first and second bit pair occurs.
Two initial rows differing only at the pin differ at tick 2 at **exactly
one site**, j−7. Flipping that first write is equivalent on the whole row
to having flipped the original pin. A later flip at that same site changes
the newly stored answer. The common two-cell drive 030302130 leaves the
western continuation independent of both bits. The next site is seven
cells west after nine ticks.

[Gate](../../../Rule30/CyclicScanDuetGate.lean) checks all four eastern continuations.
[Edit](../../../Rule30/CyclicScanDuetEdit.lean) proves whole-row transfer and both
edits. [Chain](../../../Rule30/CyclicScanDuetChain.lean) proves the same law after
every prefix. Successive stages use different sites. The single running
bit carries information between them.

## Relay accepts a raw bit and releases it to Meter

The eight bits of integer 18 just west of the live bit give exactly
`Relay.live E`. [Hub](../../../Rule30/CyclicScanHubRelay.lean) starts with a rebuild,
then reads. From site j the saved bit at j−5, new pin at j−18 and zero
latch at j−10 are visible after 12 ticks. After 29 ticks the gate result
at j−16 has the same nine-cell format. The entire sequence is prepared
from the modes and pins without knowing E.

At the end of [any finite list](../../../Rule30/CyclicScanHubChain.lean), four
ticks using the fixed moving drive 2300 produce the complement at j−4.
All lower cells are free. The [same drain](../../../Rule30/CyclicScanBusDrain.lean)
on a high rather than low Braid output pin uses drive 3211 and preserves
polarity. The latter case lets [all 16 gates](../../../Rule30/CyclicScanBusGate.lean)
accept a fresh pin at j−8 and emit a result at j−10 after 12 ticks, with
a raw [handoff](../../../Rule30/CyclicScanBusChain.lean) at j−14 after 16 ticks.

[Board](../../../Rule30/CyclicScanHubBoard.lean) composes these stages and also
admits an upstream [majority chain](../scan_vote/README.md) when the first
Duet stage is present. [Route](../../../Rule30/CyclicScanHubRoute.lean) and
[Install](../../../Rule30/CyclicScanHubInstall.lean) prove the all-time alarm on
the composed scan, Duet, Bus and Relay board. [Code](../../../Rule30/CyclicScanHubCode.lean)
gives a finite patch over two common periodic exteriors.

Let m be the record count and a, g, k the numbers of Duet stages, arbitrary
gates and Relay rounds. Contact time is
`t = 213 + 14297 m + 9 a + 16 g + 29 k + 4`. The number of Canal links
is `n = (t mod 34) + 8 floor(t/34) + 8 + 26(r+1)` for extension r.
Normal priority reports exactly for a final high Relay value. The first
low pair then ends at `t + 72 + 129(n−1) + 117 + 73`. The optional high
priority pin forces the first report one 26-tick lap earlier.

This is a finite serial computation with an independent pin program.
The pins can vary, but their sequence is supplied in advance. The number
of active stored bits stays bounded. A normal live result selects release
or silence at a prepared date. Generating arbitrary new pin programs
during evolution and closing that loop remain open.
