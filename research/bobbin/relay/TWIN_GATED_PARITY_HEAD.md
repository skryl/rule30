# A first local result and a conditional return

The [parity receiver](TWIN_GATED_PARITY.md) and the
[two-count return](TWIN_GATED_PARITY_RETURN.md) have a first result
that can be recognized without knowing the pulse count, the tick,
the checkerboard phase or a target position. The result itself
determines when the next physical switch will act at that pair of
cells. Rule 30 performs the switch even if no reader is present.

## What to watch

Start a cursor at the first broken `01` pair of the western
checkerboard. On the two-count layout this is always **site −951**.
On a finite program of k instructions it is `−(22+1958k)−43`.
At every tick inspect 14 cells starting at the cursor and going east.
The first of the following four prefixes to occur is the result.
Order within a row is west to east.

| Prefix | Low bit p | Marker c | Last four cells | Delay |
|---|---|---|---|---|
| `1100100` | 0 | 0 | 0100 | 5 |
| `1101011` | 0 | 1 | 1011 | 3 |
| `00100010001011` | 1 | 0 | 1011 | 0 |
| `00100010001000` | 1 | 1 | 1000 | 0 |

If no prefix matches, advance one tick. Move the cursor east by
four sites if the first five bits were `10001`, two if they started
with any other `100`, and zero otherwise. The
[five-bit movement proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadTrack.lean)
works for any continuation east of the broken pair. The
[local test](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadRead.lean)
reads no other part of the row. Its largest displacement in a tick
is four sites. It is a passive external observer.

The four output cells are OR, NOR and two copies of XOR. The delay
is the time until the **first** `0010` at the same cursor position
from the result onward. Until then the position stays the first
broken pair. The four cells become `0000` two ticks after `0010`.
After two more ticks the first pair is repaired. The
[delay proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadDelay.lean)
allows arbitrary bits beyond the matching prefix. The
[switch proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadFire.lean)
derives all of these changes from ordinary local updates.

## Why no earlier result can occur

During a complete 15-tick pulse, the receiver alternates between
two known phases. Each phase has 15 checks, one for each tick.
The initial four ticks of the single-program layout and 28 ticks
of the two-count layout have separate checks. After the first low
only nine more trits are prescribed. Bit masks propagated from
them suffice to rule out all four prefixes at every earlier tick
and establish the correct prefix 28 ticks after the low. They
also certify the entire western half-line before the observed edge.

[Pulse induction](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadStock.lean) ·
[First occurrence](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadFirst.lean) ·
[Two source models](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityHeadOutput.lean)

For any legal k-instruction program the number of pulses is
`R = 91k+i`, where i is the final count. The low bit p belongs
to R and c is the generated marker. The proof gives the date
`4+15R+28`. For the two-count layout, the date is `28+15R+28`.
On a legal debit `R = B+62+i−[j≠0]`, where B is even. The
returned p is therefore the low bit of the **modified** count.
These dates are consequences of the construction. The reader
uses neither date.

For `N=i=1` the same observer starts at −951 on all four launches.

| j | c | First result tick | Cursor | First subsequent 0010 |
|---|---|---|---|---|
| 0 | 0 | 698681 | 697727 | 698681 |
| 0 | 1 | 698681 | 697727 | 698681 |
| 1 | 0 | 698666 | 697719 | 698671 |
| 1 | 1 | 698666 | 697719 | 698669 |

The result is tied to the tracked edge. There is no exclusion of
matching patterns elsewhere in the row or after this first result.
All these finite launches eventually produce a result. Deciding
whether an arbitrary source computation halts and giving fresh
arithmetic meanings to later visits remain open.

The [AVX-512 replay](bobbin_relay_rail_twin_gated_parity_head.py) took
an ordinary forward sample every tick of 16 programs and all four
larger cases above. Its finite windows cover the moving cursor and
the ensuing repair. The [tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_head.py)
also check all 16,384 candidate 14-bit windows.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadOutput
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_head
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_head --full
```
