# A computed NOR answer selects a new destination

A single 1 between two blank tails gives an explicit link from one
pair of command addresses to another. The first pair receives two
copies of a bit. Its second NOR answer becomes the selector for the
new pair. Both new commands start high. Exactly one goes low, and
two more NOR gates use the updated commands. This happens on the
ordinary Rule 30 orbit, with a fresh set of addresses every 80 ticks.

In a diagnostic copy, changing the first result redirects the
update while preserving the new pair's initial values. No further
intervention is needed. Changing the intermediate answer alone
also redirects the update.

## Replay

Run each command from the repository root.

```sh
python -m research nor_handoff
python -m research nor_handoff --early
python -m research nor_handoff --late
python -m unittest discover -s tests -p 'test_nor_handoff.py'
```

Addresses move one site right per tick. At time $t$, address $j$
is the physical site $j+t$. All gate inputs and outputs below
are literal cells.

| Event on the first block | Tick | Address | Ordinary | Early flip | Late flip |
| --- | --- | --- | --- | --- | --- |
| First NOR result after any flip | 803 | −1012 | 0 | 1 | 0 |
| First copy read | 815 | −1023 | 0 | 1 | 0 |
| Second copy read | 818 | −1032 | 0 | 1 | 0 |
| Computed answer before any late flip | 819 | −1033 | 1 | 0 | 1 |
| Selector used | 819 | −1033 | 1 | 0 | 0 |
| New pair before the update | 819 | −1046, −1042 | 11 | 11 | 11 |
| Right command read | 835 | −1042 | 1 | 0 | 0 |
| Right NOR answer | 836 | −1043 | 0 | 1 | 1 |
| Left command read | 837 | −1046 | 0 | 1 | 1 |
| Left NOR answer | 838 | −1047 | 1 | 0 | 0 |

The tests are alternatives. The result makes no assertion about
changing both selectors in the same block.

## The repeatable interface

Let $t=803+80i$ and $j=-1046-160i$. The first selector is written
at $j+34$. The two old commands at $j+14,j+23$ start as 10.
The first selector is copied to the high address at $t+12$ and
to the low address at $t+15$. Each copy enters a NOR with operand
zero. The second answer at $t+16$ is the new selector at $j+13$.

Both new commands still hold 1 at this tick. In a diagnostic copy,
independently set these two cells to $x,y$. For either timing of
the selector test, if the new selector used is $c$, the observed
new commands are

$$
x' = x \oplus c, \qquad y' = y \oplus (\neg c).
$$

The selector chooses which of the two **raw command values** is
toggled. Each of those values then changes a third cell at a
NOR gate. Every one of the 16 permitted settings of the test
timing, selector and command bits restores exactly the same next
631-cell left-moving section. All settings can be chosen
independently on all later blocks.

The two new commands, their selector and their reader markers
return together on a sparse sequence of common visits. Start with
block $K(0)=0$. Set $P(i)=2^{1047+160i}$ and
$K(n+1)=K(n)+P(K(n))$. At the second selector tick of block $K(n)$,
all blocks $K(i)$ for $i\le n$ have returned to their own second
selector state on the full suffix from their left reader marker.
Their two updated commands are read 16 and 18 ticks later. This uses
the blank right tail and the fact that later tests lie strictly
to the left. The common clock is far too slow for direct replay.

## What is still missing

This construction supplies one directly tested link between
successive command pairs. The next 80-tick block starts fresh.
The ordinary run takes the same branch each time in this layout.
The separate [two-address router](../nor_router/README.md) takes both
branches. Neither result supplies an unbounded chain in which
each destination controls the next update, or a fixed-site alarm.

## Lean files

All the following statements are in `Rule30.NorHandoff`.

| File | Main results |
| --- | --- |
| [NorHandoff](../../../Rule30/NorHandoff.lean) | `Table.reset`, `invariant`, `actual_source`, `actual` |
| [NorDestination](../../../Rule30/NorDestination.lean) | `fanout`, `handoff`, `inputs`, `routed`, `direct`, `autonomous` |
| [NorRevisit](../../../Rule30/NorRevisit.lean) | `compatible`, `returned`, `simultaneous`, `growing` |
