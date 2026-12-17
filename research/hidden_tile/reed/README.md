# One memory site receives two successive Queue commands

Use cyclic appendants (ε, 1) and mark phase 0. On every two-bit
tape ab the same ordinary Rule 30 site stores a, then b. The only
second marked head is the symbol written by phase 1. A fixed western
pulse rearms the [Mast receiver](../mast/README.md) for this second
write. All four inputs share the entire initial row below site 45
and above site 81.

[Reed.firstRead and Reed.lastRead](../../../Rule30/HiddenTileReedRead.lean)
read the memory at site 0. The first samples are at 700 + 14k for
0 ≤ k ≤ 243. The second samples are at 4701 + 14k for every k ≥ 0.
The same detector reports nine ticks after any of these samples
exactly when the sampled bit is one.

## Exact reports

The detector tests 0x546c4 at **sites 5 through 23** on every tick,
lowest bit first. The first train, when present, is 275 + 14k for
0 ≤ k ≤ 274. The final report of that train is at 4111. A second
train, when present, is unbounded.

| Tape | Marked Queue launches | Site 0 samples | First train | Second train |
| --- | --- | --- | --- | --- |
| 00 | none | 0 then 0 | absent | absent |
| 01 | 790 | 0 then 1 | absent | 4710 + 14k |
| 10 | 0 | 1 then 0 | present | absent |
| 11 | 0 and 786 | 1 then 1 | present | 4346 + 14k |

[Reed.commands](../../../Rule30/HiddenTileReedQueue.lean) accounts for every
detector hit by a successful raw marked command on that same orbit.
Each hit follows its associated launch and belongs to exactly one
of the two commands. Repeated hits within one train read stored
memory. Reed.detects proves eventual agreement with the marked
cyclic tag predicate on all four inputs. The Queue observer uses
period two, shape [0,1] and one raw program bit. The physical
detector receives no information from that observer.

## Causality and resetting

In each experiment change just the specified site at the specified
tick and let ordinary Rule 30 continue.

| Original | Changed head | Tick | Site | First train after edit | Second train after edit |
| --- | --- | ---: | ---: | --- | --- |
| 01 | Writer | 6 | 72 | absent | absent |
| 01 | Generated | 790 | 849 | absent | absent |
| 10 | Initial | 0 | 77 | absent | absent |
| 11 | Initial | 0 | 77 | absent | 4710 + 14k |
| 11 | Writer | 2 | 71 | present | absent |
| 11 | Generated | 786 | 849 | present | absent |

The two later interventions on 11 preserve every one of the 275
early reports. The initial intervention on 11 gives the ordinary
01 encoding, changing the onset of its surviving second train.
[Reed.writer, Reed.child, Reed.first and Reed.retained](../../../Rule30/HiddenTileReedVeto.lean)
prove these outcomes. Reed.initialSite, Reed.writerSite and
Reed.childSite identify the actual physical heads and the loss
of positive parses at the corresponding edited launch.

In another comparison omit the western reset and use the original
Mast wall. Leave the spacer and Queue field identical. On every
input the first bit is then stored forever from tick 700, before
either possible generated mark. With the reset, the second bit is
stored forever from tick 4701. [Reed.frozen and Reed.replaced](../../../Rule30/HiddenTileReedContrast.lean)
place both memories in the closed Mast states, so later replacements
from site 32 eastward cannot change the stored value.

## One finite installation

At sites 0 through 44 put 0x73a486029c7. At sites 45 through 81
place the common [Retry format](../../compass_queue/flare_retry/README.md).
The upper tail is blank.

~~~text
d = 24 if a else 21
fuel = 0x1e5f68ec78 XOR (a << 32) XOR ((1−b) << d)
~~~

The two raw input taps are 77 and 45+d. At fixed a, changing b
changes exactly its one tap. Changing a also selects the second
address. No input bit chooses the spacer or reset.

The western installation uses two finite words A and B indexed
by temporal position, low bit first. They have 4225 initial bits
and a repeated fourteen-bit suffix.

| Positions | A | B |
| --- | --- | --- |
| 0 through 4101 | 293 copies of 0x377f | zeros |
| 4102 through 4224 | 0x6e03ff77fddff77fddff77fd7f4037f | 0x1f800000000000000000000003fc00 |
| repeated suffix | 0x377f | zeros |

Place the low bit of A at site −1. Replace the pair by
(shift(A) XOR (A OR B), A) and repeat one site farther west.
Here shift drops the low bit and copies bit 4225 into position
4238. [Reed.returns](../../../Rule30/HiddenTileReedPeriod.lean) proves
the exterior from site −24221 westward has period 728. The pulse
is part of the initial row. The checked trajectory supplies all
later western values through the ordinary local rule.

This is one fixed rearming interval on a two-bit tape. It leaves
open an unbounded sequence of autonomous writes.

Import Rule30.HiddenTileReedContrast. Run `python3 -m research hidden_tile_reed`
for a full-margin replay of all fourteen histories, including the
four comparisons with no reset.
