# Choosing one full sender among infinitely many local copies

[Series.series](../../../Rule30/CopperSeries.lean) realizes an unbounded
sequence of local appearances of the [scheduled sender](../scheduled/README.md)
on a single ordinary Queue orbit. Choose an index M, starting at zero.
Exactly appearance M has the [complete clock medium](../unique/README.md).
The other appearances reproduce any prescribed finite portion of the
experiment, including as many successful packet relays as requested.

**The selected index is supplied during preparation.** The construction
separates a real transmission to a remote stationary receiver from
arbitrarily many convincing local copies. It does not select M from
the outcome of an unbounded cyclic tag run.

## What the copies reproduce

Fix a command, its surviving word and a tap k deep enough to retain
the original and resulting tapes including their end tests. For
either head bit there is one run. Both runs use the same sequence
of dates and locations. The western preparations can differ.

* Choose any width W west of the sender. All appearances agree within
  each run on that strip, the sender itself and every cell farther
  east. At t ticks after each appearance the agreement holds from
  relative site t − W eastward.
* On a one, each appearance produces a first local `01` and the
  sixteen packet bits `0xadb` at station n links west after exactly
  `72 + 129n` ticks whenever `72 + 170n ≤ W`. Here “first” is
  measured from that appearance. On a zero the corresponding finite
  observations see no such hit. [Local](../../../Rule30/CopperLocal.lean)
  proves these statements using ordinary Rule 30.
* Put the stationary receiver more links west of the Mth sender
  than the elapsed tick count at M. Its clock has been intact from
  time zero. A one causes its first hit at the predicted delay from
  M. A zero keeps its clock intact forever. Earlier local reports can
  be made arbitrarily numerous.

## Timing

[Residue](../../../Rule30/CopperResidue.lean) and
[Appointments](../../../Rule30/CopperAppointments.lean) allow any far-west
phase modulo 533. For an earliest allowed strobe A after the command
has completed, they find a valid reading D in
`[A, A + 533 × 2^(k+1))`. The factor 533 is odd and the Queue period
is a power of two. Delaying by a whole tap period can therefore reach
any requested clock phase.

[Encore](../../../Rule30/CopperEncore.lean) spaces appearances by
`533 × 2^(k+1) × 2^(31+W)` strobes. This sufficient spacing can be
large. Restoring the upper rays and doubling the return time for
each further western cell gives exact equality of entire strips at
all these dates. There are M earlier appearances and infinitely many later ones.

Run `lake build Rule30.CopperSeries` and
`python3 -m unittest tests.python.copper.test_copper_series`. The native check uses
a smaller blank-tailed sender at ticks 16,384 and 32,768. It illustrates
local recurrence only. The full Queue statement is proved in Lean.
