# Seven-tick literal choices and a stationary alarm

Import `Rule30.CompassBellCrestPivotPortRoute`. The namespace is
`Rule30.HiddenTile.Difference.Pivot.Port`. The computation consists
of an arbitrary finite sequence of binary choices, then one terminal
choice at [Pivot](../crest_pivot/README.md). The physical result
of each choice is the selector of the next one.

## A local step

At the start of the step, read the following sites in a 15-cell window.
All the other sites between j−14 and j are zero. Everything outside the
window is unrestricted.

| Site | Bit |
| --- | --- |
| j−8 | 1 |
| j−7 | complement of b |
| j−4 | a |
| j | incoming selector s |

After seven ticks site j−7 holds a if s was zero and b otherwise.
In the moving frame, the pair starting on ray j−14 is 0, 0, 0, 3, 0, 3, 0
through those seven updates, with the lower site first. The entire pair
sequence is independent of the three data bits. The proof in PortMux
uses just the fifteen input cells and the local Rule 30 update.

At initialization a backward pass applies that fixed pair sequence
to prepare the remaining western part of the row. No previous answer
enters this calculation. During the orbit the row is never edited.
The next test starts at j−7 with another pair a, b and the selector
just generated. Each choice may copy, negate or discard its selector.

## Physical dependence

In a separate diagnostic run, flip any subset of the three data sites
at a chosen test. `State.intervene` proves the exact next physical bit and
first stationary report or permanent silence after any such change.
The theorem `entries` connects this to ordinary inputs. Altering just
that pair of entries in the source word yields exactly the reached row
with the indicated sites flipped at this test. Every other site in that
entire row agrees. `finalEntries` proves the same for the terminal pair.

An especially simple experiment uses only distinct-entry pairs.
Two ordinary installations with opposite initial selectors differ
in exactly one initial cell by `single`. Theorem `opposite` proves they
continue to read opposite entries at every test. With terminal pair 01
the theorem `decision` says that changing a chosen test's entries
reverses eventual detection exactly when the currently selected entry
changed, provided all later pairs are nonconstant. This includes
arbitrarily long walks with either entry individually decisive.

## Installation and dates

The binary input to `load` is the initial bit, terminal pair and k
successive instruction pairs. The patch length is 22925 + 2291k.
The initial selector occupies site 854 + 87k. Each step uses seven
ticks and moves seven sites west. A copy packet and a clock region
then transport the generated selector to a terminal test.

The detector checks six zeros at sites −14 through −9 on every tick.
Theorems `correct` and `eventually` prove that its first occurrence
or its permanent absence is determined by the final physical choice.
At tick T = 5509 + 551k the sites −28, −21 and −9 hold the complemented
first terminal entry, second entry and generated selector. No earlier
report is possible. The following dates apply to ordinary runs.

| Terminal pair | Selector 0 | Selector 1 |
| --- | --- | --- |
| 00 | never | never |
| 01 | never | T + 20 |
| 10 | T + 22 | never |
| 11 | T + 18 | T + 24 |

PortGuard proves silence throughout all prior choices by recovering
part of the eventual clock region on each previous row. PortStage
excludes early hits during transport of both pulse phases. The
negative cases acquire a permanent alternating western region.

## Replay

    python -m research compass_bell_crest_pivot_port 001100110 --all-flips
    python -m research compass_bell_crest_pivot_port 101100110 --all-flips
    python -m research compass_bell_crest_pivot_port 011100110
    python -m research compass_bell_crest_pivot_port 111100110
    python -m unittest tests.python.compass_bell.test_compass_bell_crest_pivot_port

These use pairs 10, 01 and 10. The first two runs visit selectors
0110 and 1001 and give silence and a hit at 7182 respectively.
Each replay with all flips adds 28 independent perturbation runs.
The last two ordinary runs first hit at 7180 and 7186.

There is one live bit and the instruction count is fixed at launch.
The step generates the next selector. It does not append further
instructions. Unbounded cyclic tag production and detection after
an unknown number of generated commands remain open.
