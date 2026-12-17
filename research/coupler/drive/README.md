# The half-line problem for indefinite reload

The [ten-cell program](../cell/README.md) has an exact reduction to
a one-sided Rule 30 boundary problem. Number the sites of the
remaining eastern half-line starting at zero, the sample site.
The sole western neighbor has the repeating 22-tick time word
`0x3dc7fe`, earliest bit first. Ask for a half-line whose site
zero is low every 22 ticks, starting at zero.

[Half](../../../Rule30/CouplerCellHalf.lean) proves existence of such a
half-line equivalent to existence of an indefinitely reloading row.
The proof stitches any solution into an ordinary Rule 30 row on
phase-2 Flare. The ten cells themselves regenerate the required
western column. No cell is changed during the orbit. The theorem
allows arbitrary eastern tails, so a positive solution would still
need a finite-patch implementation for the intended machine.

## Repeating a single time word

[Drive](../../../Rule30/CouplerCellDrive.lean) proves the entire ten-cell
trace of a reload. [Profiles](../../../Rule30/CouplerCellProfiles.lean)
shows that a single low sample allows at most 50 possible 22-tick
time words at the sample site. [Repeat](../../../Rule30/CouplerCellRepeat.lean)
shows that **two successive identical time words** must belong to
the following seven candidates. The additional column in the table
is a separate finite search for an infinite repetition of just
that word.

| Time word | First empty strip width in the search |
|---|---|
| `0x170aa` | 40 |
| `0x970aa` | 28 |
| `0x972aa` | Unresolved |
| `0x15700a` | 68 |
| `0x15702a` | 30 |
| `0x297054` | Unresolved |
| `0x2972aa` | 34 |

[The search](coupler_drive.py) appends a site to the east at
each step. It retains only edges on cycles of valid strips,
with a free eastern bit every tick. Width counts from the first
program cell. A cycle in any wider strip must project to a cycle
at every earlier width. The search stops at its state budget or
at width 68. The emptiness checks are computational evidence.
The seven-candidate bound is checked in Lean.

The [272-reload example](../cell_replay/README.md) begins with
`0x297054`. Neither surviving word has a proved infinite
extension. A solution may also use a nonrepeating sequence
of time words.
