# Independent data cells and an unknown first generated mark

Import `Rule30.WatchHeadCanalGridWindow`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid`.

Take an arbitrary finite word w of length m. The raw program
has appendants `0`, `1`, `1` and marks phase two, counting from zero.
Replace each b in w with `100100100` for zero or `100100010` for one.
Each nine-symbol block makes exactly three nonempty appends,
producing `00b`. Every phase-two command on the original tape
reads zero. The first generated mark is therefore at command
`9m + 3i + 2` if the first one was at index i in w. With no ones
the source empties and never marks. This tests a marked command,
which is distinct from testing for the empty tape.

The physical encoding projects the eighth bit of each block.
It writes them as literal single cells at sites
`−533(2^(36m−7) + i) − 5`, using natural subtraction in the
exponent. The period-533 background at all these sites is zero.
Apart from those independent cells the entire row is fixed, even
across lengths. There is no search for i in the launcher.

The fixed detector is 000111 on sites 0 through 5 at every tick.
At `Tj = 533(2^(36m−7) + j) + 5`, if all preceding bits were zero,
it sees 100111 for zero and 000111 for one. It sees no earlier
000111. The next trial is 533 ticks later. With no ones the
detector stays silent forever. The first positive tick lies
strictly inside the first marked command on the moving Queue.

## Checking the result

* `letter`, `plain`, `intact`, `placed` describe the literal input
  positions, unchanged background, and finite patch encoding.
* `sample`, `request`, `earlier`, `off` handle the stationary detector.
  The rightmost difference advances exactly one cell per tick,
  preserving all later cells until its arrival. `edit` tests a
  diagnostic replacement of site zero on the inspection tick.
* `generation`, `history`, `aligned` identify each reached source
  visit. `loaded`, `live`, `previous`, `boundary` recover the raw
  table and show the actual moving Queue commands up to the visit.
* `report` gives the number of prior writes, both first occurrences,
  and the strict interval at the unknown first one. `exact`
  and `moving` give the two unbounded equivalences.

Run `python -m research watch_head_canal_grid 1 --short`. On the full board
the program makes three earlier appends. The first generated mark
is command 11, whose interval runs from tick 120097301938 to
961910891954. The first alarm tick is 286152196101. The Python
checker uses the verified periodic phases, the rightmost ray and
launch arithmetic for these large tick counts. The short example
reduces the common displacement and directly simulates every tick.
Its alarm at tick 538 illustrates the physical detector only.

## Scope

Only the ordinary evolving row is used for physical detection.
The moving Queue interpretation uses a launch age and raw field
lengths. The detector reads a projected input bit. The generated
Queue head is not established as its causal driver. The positive
case has the strict interval guarantee. Earlier negative detector
trials are ordered, with no requirement that their times coincide
with the corresponding negative command boundaries. This covers
arbitrarily many independent inputs for one fixed code and table.
The displacement is exponential in input length.
