# No three-sweep charged divider in the finite graph check

The [scanner reduction](CyclerTwinScanner.md) requires a charged
five-to-one divider. Lean excludes one or two sweeps. At three sweeps,
a finite graph tests a necessary condition at every positive mass.

**Status.** Lean proves the reduction and the sufficiency of the
certificate. Native enumeration succeeds in checking the certificate.
The large table check remains outside Lean. The conclusion concerns
the five-rule source scanner. It gives no impossibility result for
general source computations or for Rule 30.

## Running five words in parallel

Let U have mass m. Let X be its first output, so that X has length
m. Let d be its nonzero displacement modulo five. The five copies of
U emit the successive translates of X by 0, d, 2d, 3d and 4d. They
must recover U in two more sweeps, restoring both phases.

Record the pair of phases entering each translated block. Store them
in a board with five slots, indexing a block by its **offset** i.
A step on input x processes the label i+x in slot i through two
sweeps, recording the two outgoing phases. Its cost is the sum of
the masses of the five resulting output words. All additions of
labels and phases are modulo five.

Reading X must take an initial board s to the board whose slot i
is s(i+d). This holds also for the last translated block, because
both phases return. The total cost is exactly m. The board has
25^5 possible values.
[Lanes](../../../Rule30/BobbinLogicReturnCyclerTwinLanes.lean) and
[Costs](../../../Rule30/BobbinLogicReturnCyclerTwinCosts.lean) prove
this condition in `Cut.Lanes.boardOf`.

## A certificate of failure

Assign each board s a nonnegative integer V(s), invariant under
rotation. For every edge from s to t with cost c require

~~~text
V(s) + c >= 1 + V(t).
~~~

Summing over the m edges gives equality since the endpoints are
rotations and the total cost is m. Each individual edge must
therefore have equality.

For each starting board k, give a set of boards containing k and
closed under equality edges. Check that no equality edge from this
set ends at any of the four nonzero rotations of k. The empty path
is irrelevant since m is positive. This also handles a board fixed
by rotation.

[Tilt](../../../Rule30/BobbinLogicReturnCyclerTwinTilt.lean) proves
`Cut.Lanes.Certificate.excludes` for the divider and
`Cut.Lanes.Certificate.scanner` for the scanner, both conditional
on these two tables.

## Reproduction

[duo_three.cpp](duo_three.cpp) computes V starting from all zeros.
For eight rounds set each entry to the maximum of zero and all
1 + V(t) − c over its outgoing edges, reading the previous table.
The checker verifies all inequalities and rotation invariance
independently of convergence. It computes the closed sets by
breadth-first search and checks the endpoints before discarding
repeated vertices. For starts without an equality edge the singleton
set suffices. The Python test independently replays the 125 possible
single-slot steps.

~~~text
boards 9765625 edges 48828125 tight 842450
starts 835365 max-reached 20 rotations 0
~~~

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinTilt
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/duo_three.cpp -o /tmp/duo-three
/tmp/duo-three
python -m unittest tests.python.bobbin.test_bobbin_logic_return_duo_three
~~~
