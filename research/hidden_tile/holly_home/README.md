# Rewriting three bits at fixed sites

[Holly.Home.stationary](../../../Rule30/HiddenTileHollyReturn.lean) proves
that **any of the 16,777,216 maps on three bits** can be applied to
the register at sites **4, 6 and 7** in **69,537 ticks** of ordinary
Rule 30. These sites have weights 4, 2 and 1. The machine returns
the answer to exactly the sites it read. All eight inputs use the
same western program. Every site east of the selected
[initial packet](../holly/README.md) is arbitrary.

[Aligned.stored](../../../Rule30/HiddenTileHollyStream.lean) holds at every
multiple of 69,537 on one orbit. If the initial digits encode i,
and turn k specifies map fₖ, the next digits encode fₖ applied to
the current register value. No intermediate write by the simulator
is needed. Commands are supplied initially and the address of
the reread stays fixed. The data move during each turn.

## How a turn works

| Tick | Origin | What happens |
| --- | --- | --- |
| 0 | 0 | Read a three-bit packet. |
| 325 | −150 | Complete 25 steering commands. |
| 965 | −790 | A blank spacer delivers the packet to the launch patch. |
| 58836 | 4480 | A common 426-site receiver begins a 314-tick conversion. |
| 59150 | 4794 | Reach one of eight different 24-site packets. |
| 59241 | 4752 | Recover a permuted three-bit register after seven commands. |
| 69537 | 0 | Apply the requested function and undo the permutation. |

The [eight incoming labels](../holly_pass/README.md) reach the
eastern end of the receiver at offsets of 0 through 63 ticks in
steps of nine. The receiver operates in a frame moving one site
east per tick. Its western two cells stay independent of the label.
This makes it possible to prepare the entire remaining program
from the west, before the first input has been chosen.

[Edge](../../../Rule30/HiddenTileHollyEdge.lean) tracks a known prefix and
a set of possible four-bit endings. [Chart](../../../Rule30/HiddenTileHollyChart.lean)
checks all eight traces in the Lean kernel. [Receive](../../../Rule30/HiddenTileHollyReceive.lean)
and [Install](../../../Rule30/HiddenTileHollyInstall.lean) use these checks
to recover a packet and preserve a specified western continuation.
The values at tick 59241 for inputs 0 through 7 are 6, 4, 7, 0, 5,
3, 1 and 2. Correct this fixed permutation when compiling the last
792 elementary commands.

Each eastward step costs ten ticks. More generally,
[Flight.output](../../../Rule30/HiddenTileHollyReturn.lean) puts the new
register at origin n − 5752 after 12017 + 10n ticks for every
n ≥ 40. Choosing n = 5752 cancels the displacement.

## Repeating the program

[Supply](../../../Rule30/HiddenTileHollySupply.lean) and
[Stream](../../../Rule30/HiddenTileHollyStream.lean) construct the infinite
western tape by stabilizing its finite suffixes. The first k turns
fix the last 69537k cells. The return theorem also restores every
negative site of the remaining tape.

[recurring](../../../Rule30/HiddenTileHollyPeriod.lean) proves an ultimately
periodic command stream has an initial encoding with finite data,
a periodic western tail and a blank eastern tail. Both periods and
the western program are common to all eight inputs. The bound
proved for the western period is very large. The finite replay
below uses only the required commands.

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_home 7 23456701 76543210 00002237
python3 -m unittest discover -s tests -p test_hidden_tile_holly_home.py -v
lake build Rule30.HiddenTileHollyPeriod
~~~

The [replay](hidden_tile_holly_home.py) reads 111 → 001 → 110 → 011.
The [tests](../../../tests/python/hidden_tile/test_hidden_tile_holly_home.py) exercise all eight
inputs under the same three turns. The register still has only eight
possible values. Sampling three sites at the end of each turn uses
an external reader. This construction alone proves neither an
intrinsic halt alarm nor an unbounded memory.
