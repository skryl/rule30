# Five-rule Bobbin handoff, December 21

The latest completed results are in
[CyclerTwinBudget](../../../research/bobbin/logic_return/CyclerTwinBudget.md)
and [CyclerTwinFold](../../../research/bobbin/logic_return/CyclerTwinFold.md).
Start with those and [the full criterion](../../../research/bobbin/logic_return/CyclerTwin.md).
No passing unbounded controller has been found. All results concern
the five-appendant source. A general simulation of that source on
Rule 30 with an intrinsic alarm remains separate.

## Unfinished lead

Write t = g + z for the number of extra passive cells at the first
register of a take. Lean now proves 0 ≤ t ≤ 8. The theorem
`Front.rangePush` gives the exact combined matching lengths at the
two output cuts of the three incoming western digits. They must be
t+1, t+26 and t+51, respectively, for the stopped blank cycle.
Use those bounds to synchronize a backward search from the two cuts
with the six single-front phase checks. The nominally unbounded
mismatch at a cut can have only finitely many lengths on these
branches. The rest of each controller still has unbounded length.

Exploratory short-clock searches returned
[a compact single division and digit read](../../../research/bobbin/logic_return/CyclerCompact.md)
with a changed suffix. The other scratch trajectories did not
yield validated autonomous returns. Treat that search as incomplete.
