# A fixed local reader for the Series marked head

The Series family uses one 36-phase cyclic tag table, a restricted
language of binary input tapes and one period-533 background. A command
takes 13 ordinary ticks. The original comparison and Series installers
are unchanged. All results here concern ordinary Rule 30 or explicitly
identified one-cell diagnostic interventions.

## The earliest report

`CompassBellCrestFocusMarker` proves that the six-cell word `100010`
at sites −1 through 4 first appears at **13j** if the first marked
command is j. This is the start of that command. The detector checks
every tick. The word may recur after its first appearance. The existing
two-cell `01` detector at sites 0 and 1 first reports at 13j+11 and
remains high for four consecutive ticks. At 13j+15 it is low.
Both detectors remain silent for all time on negative Series inputs.

## What moves

In `Canal.Compare.Series.Wire`, the function `localBit` takes just the
current row. It reads the phase from sites −5 through 0 and follows
one ordinary cell with known polarity. The selected positions and
polarities in a single command are

    tick   0   1   2   3   4   5   6   7   8   9  10  11  12
    site   4   5   4   3   4   3   2   1   2   1   2   1   2
    sign   −   +   −   +   −   +   +   −   +   −   +   +   −

At every tick of every live command, including its last tick,
`Wire.reports` identifies this reading with the marked predicate.
`Wire.physical` identifies it with the actual tape head when the
current phase is the table's marked phase. Other phases give zero.
The reader does not use the input, time, command number, source
trace, or an eastern launch schedule.

`Wire.travels` proves adjacency. `Wire.actuates` proves that replacing
only the sending site with either encoded value causes that value
to be read one tick later, at every internal transition. Replacing
site 4 just once at the start sends the chosen bit through all
13 readings and causes exactly the chosen alarm at tick 11.
Suppressing a true report in this way locks the detector for all
future time. The unmodified simulation makes no replacements.

## Certificate structure

`Blind.Start` asks only for the western medium and one of three
five-cell prefixes on the east, packed low site first as 4, 20 or 28.
There is no condition on the remaining eastern sites. A 69-state
table forces every first alarm to phase 11. A Boolean formula on
sites 4 through 12 at the command boundary determines the phase-10
gate at site 2 and phase-11 alarm. The same three prefixes suffice
at each later command before a report.

A stronger 95-prefix certificate starts with nine east cells. Each
step extends the prefix only when needed and checks both possible
values for each new bit. The resulting exclusion of `001001` at the
boundary eliminates false early readings. The Series positive
branch additionally uses the original pulse certificate at step
118 of the final crossing. All finite checks use Lean's kernel.

Run `python -m unittest tests.python.compass_bell.test_compass_bell_crest_focus`.
The checks include every one of the 384 local inputs, a silent
simulation, and, with orbit_fast, all 689 marked-phase visits up
to the first report of the height-one positive example.

This is still the restricted Series simulation. General tables and
arbitrary tapes lack an installer producing these head values.
