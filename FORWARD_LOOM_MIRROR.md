# Mirror

`ForwardLoom.Mirror.code` is a finite patch encoder on **every** input
of the sparse 14-slot cyclic tag program. On the ordinary Rule 30
orbit both of these events are equivalent to reaching a marked command.

* Site zero differs from itself 101 ticks earlier.
* Sites 0 through 4 read `00100` at one instant.

On a negative input the five sites keep their original periodic stock
forever. The source language is nonregular for either test. The source
equivalence is an algebraic reduction. The physical marked commands
below belong to a chain of two-command Queue jobs. This does not
identify the jobs with the successive sweeps of the sparse program,
nor give a universal halt signal.

## Where the comparison takes place

For equal-length independent bit fields `u` and `v`, use `direct n u v`.
The corresponding raw sparse input `SparseTag.pair u v` has one free bit
per 14-cell frame and fixed D and E frames. Its first sweep produces
as many U tokens on each arm as there are ones in that field. A mark
is reached exactly when the populations differ. The constructor copies
`u` and complemented `v` into one sign list. For each ordered pair of
positions it writes three separate literals `a,b,b`. It takes no
population, equality, XOR or deadline from the input.

Each literal occupies its own strip in a 10,305-cell packet. In order
from the high end, the fields have widths 2,535, 3,885 and 3,885.
The theorem `literals` gives their exact initial contents at offsets
depending only on the packet index and lengths. The first field is
erase-turn or turn-erase. Whichever pulse arrived from earlier tests,
this field sets it to the first literal. Each other field is a Weave
triple whose extra 34 ticks occur just when the **incoming pulse**
agrees with that field's bit. Theorem `first_literal` gives the
actual intermediate pulse in the moving frame. The delays accumulate
through all resets.

For all input tapes, `tasks` instead uses the finite scan and literal
routing of `SparseTag.questions`. It performs this preprocessing outside
the orbit. It repeats the same construction within each sign list and
fills unused space with `false,false,true`, worth exactly one match.
No pairwise comparison or balance test is needed by the encoder.

## The physical signal

Let `q` be the number of packets. For direct fields of length `m`,
`q=(2m)²`. On general tapes of length `L`, `q=(4L+1)²`. Write `H` for
the number of matching tests among both triples of every packet.
The sign tables imply `H≥q` with equality precisely in the balanced
case. The exact duration through the final erase is
`1697+7890q+34H`. The inverse strip to its west uses the idle pair
and only a length-based horizon `T=1697+7924q`. At tick T an arriving
pulse gives zero on a tie. Otherwise the same physical cell is still
one. The strip restores the prepared Elm receiver alongside it.
No clock reads the duration or rewrites the row during the run.

The receiver uses `n+1` identity cards, with `n=L` in the general
encoder. Let `A=T+153004n+12965` and `P=−Elm.site A`. The comparison
occurs at site P. In job k, for every k from 0 through n, the following
cells of the same orbit carry the comparison.

| Cell | Site | Tick |
| --- | ---: | ---: |
| Writer | P−7958 | T+153004k+8642 |
| Return | P−7865 | T+153004k+8740 |

`relay` and `Cedar.transcript` identify each raw writer, its move
and the generated marked head on a one. Zero gives the empty child.
On a positive run, flipping **any one** of the indicated writers or
generated heads at its own time restores permanent silence at the
station. Flipping P at T reverses the result on either branch.
These are counterfactual interventions only.

Theorems `clocked` and `report_direct` give the full clock and first
occurrence assertions. On positives the first five-bit marker is at
`Elm.date A−40` and the first 101-tick comparison failure at
`Elm.date A−18`, dated by the newer sample. The station uses neither
the length nor those times. Both observations use the same fixed
sites for every installation, with the same left period and blank
right period.
