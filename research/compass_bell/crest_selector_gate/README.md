# An arriving result selects a stationary alarm entry

Use the nine fixed sites −11 through −3. On every ordinary tick,
look for 010101101 in increasing site order. There are two independent
bits a and b, a binary word w and a nonnegative threshold k.

Let h be the number of ones in w. The detector reports exactly under
the following conditions.

| Population | Alarm condition |
|---|---|
| h < k | Always |
| h = k | a is one |
| h > k | b is one |

A change to a affects the outcome exactly on ties. A change to b
affects it exactly on higher counts. This is a physical fixed-site
alarm with no schedule supplied to the observer. The early report
when h < k belongs to the [underlying comparator](../../hidden_tile/difference/README.md).
There is still a prepared comparison time and only one final decision.
There is no general cyclic tag simulation here.

## Two actual commands on one layout

    python -m research compass_bell_crest_selector_gate 01 1 1 0
    python -m research compass_bell_crest_selector_gate 11 1 1 0

The two initial patches have 70,094 cells. They differ only within
one 8,280-cell data packet. In both runs the first table entry is
one and the second is zero. Neither has reported by tick 16,863.
At tick 16,864 the actual sites −23, −26 and −9 hold 100 and 101
respectively. The pulse has selected the first entry on 01 and the
second on 11. The first run reports at tick 16,877. The second
remains silent forever.

Full-orbit replay for all four tables gives

| a,b | On 01 | On 11 |
|---|---|---|
| 0,0 | Silent | Silent |
| 0,1 | Silent | 16,880 |
| 1,0 | 16,877 | Silent |
| 1,1 | 16,884 | 16,884 |

## A one-site causal test

For table 01 and h ≥ k the bit on site −9 itself changes the alarm.
On a separate copy at tick T, complement just that cell. A tie now
reports within 31 ticks. A higher count now locks the detector
permanently. The ordinary test uses no edit. Gate.redirect proves
both directions, including the full range of incoming prefixes.

## What is checked

Put T = 1258 + 7140|w| + 1326k. For h ≥ k the three sites at T
contain a, b and the bit indicating h > k. In the interval from T
through T + 31 a selected one reports. A selected zero extends the
stationary alternating stripe through site −4. Site −5 then stays
zero forever, preventing every future report. The proof checks
all 235 admissible incoming prefixes, splitting on unknown high
cells as needed. It also excludes all earlier reports.

The installer uses the fixed data blocks of Difference. It computes
the western stripe by inversion from T, a and b only. Changing either
entry can change many cells in this stripe. The selected table has
redundant bits as well as the two literal contact sites. The theorem
does not say that toggling either literal alone at T suffices.
Changing w at a single index can only change that index's packet.
All four tables have the same two periodic tails.

Import Rule30.CompassBellCrestSelectorGateRedirect. The namespace
Rule30.HiddenTile.Difference.Gate contains the physical contact,
alarm equivalence, independent-entry tests and encoding properties.
Replay uses the existing hidden_tile_pin --load accelerator or a
scalar inverse, then checks an ordinary orbit. Infinite silence is
provided by the Lean invariant.
