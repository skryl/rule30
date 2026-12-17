# No eventual periodic silence on the three zero-start readers

[Beat.all](../../../Rule30/PentaPostMenu.lean) proves a simultaneous obstruction for Veil, Shade and Reed. Choose any finite list of panel headers and stationary sites. Run the genuine CM2 [Example 3](../../../Rule30/TwoCM.lean) with registers `(0,y)`. For **every sufficiently large y** all these choices have the following behavior.

* The source runs forever. Each of the three external readers remains negative. Shade can have any additional word.
* At every tested station, every positive period has arbitrarily late mismatches. This allows different proposed periods and warm-ups on different inputs.
* Even removing fixed-width neighborhoods of a nondecreasing sparse calendar leaves arbitrarily late mismatches. Here sparse means that some constant `C` satisfies `8^j ≤ C f(j+1)` for all `j`. Each proposal can choose its own calendar.

The proof applies to the actual installed rows of the three readers. The rows for one fixed panel are right-moving-frame time slices of a common seed. [TrackHeartbeat](../../track/heartbeat/README.md) and its [sparse-clock extension](../../../Rule30/TrackHeartbeatUnique.lean) permit at most one frame age at a given station with periodicity outside such a calendar. [Beat.distinct](../../../Rule30/PentaPostBeat.lean) shows that different positive lengths cannot share an age. At the last flag of the shorter input the two loaders need opposite readings. Thus at most one length is exceptional. [Beat.menu](../../../Rule30/PentaPostAges.lean) takes the maximum over a finite menu, and the input lengths of both five-phase compilers exceed `y`.

This strengthens the [literal-installation comparison](../post_rhythm/README.md) for these common-seed loaders. The threshold is existential. No finite experimental horizon verifies the statement about all later mismatches. A stationary test for a particular missing word could still stay silent on nonperiodic traces. Modifying the western installation can also remove the common-seed hypothesis.
