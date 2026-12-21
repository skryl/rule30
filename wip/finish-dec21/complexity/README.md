# Clock searches and permutation generators

These are exploratory searches. The integrated graph and address proofs
start in [the complexity index](../../../research/general/complexity/README.md).
None depends on the negative searches in this folder.

## Question

Can a section of a periodic clock store an extra phase internally
while emitting the original clock? A positive example might help a
counter select an instruction without disturbing later input switches.
It would still need a gate and an initializer with proved costs.

Use the frame in which ray d at tick t is site t−d. A trit is 2 when
the newer bit of the pair is high, otherwise it is the older bit.
A new ray toggles on every nonzero input trit. The outgoing trit is
2 for a high ray, 1 for a low ray with input 2, and 0 otherwise.

* [chrono.cpp](chrono.cpp) visits every cycle of the comoving update
  on rings of widths 2 through 29. It checks whether a trit at any
  cut agrees throughout both halves of an even cycle. The
  [saved measurements](chrono-results.txt) give H=0 throughout.
  The cycle count includes only periodic states. This is a bounded
  enumeration, with no general impossibility conclusion.
* [loop.cpp](loop.cpp) and [wide.cpp](wide.cpp) look for paths
  through doubled periods that return to an earlier temporal
  component. Wide uses finite history filters and canonical rotations.
  Read the [saved output](wide-results.txt) carefully. A joint
  records a promising edge, and a RETURN would witness the graph
  condition. There are cutoffs in width and in nodes per expansion.
  The saved output has positive cut counts. It does not exhaust those
  cases. The original depth argument was not recorded.
* [phase.py](phase.py) explores returns to the twelve-trit clock
  `200212201220`. [ray.py](ray.py) checks legal temporal windows,
  and [scc.py](scc.py) tries other short clocks. The larger runs
  have node caps. [guard.py](guard.py) is a bounded search for a
  periodic transition from the alarm drive to the checkerboard.
  It does not replace the proved inverse construction.
* [pair.py](pair.py), [group.py](group.py) and [words.py](words.py)
  are the constructive search scripts behind small five-state
  permutation words. The raw generator writes a file named `arr`.
  Verify any new word on all five entering labels before integration.

## Reproduction

From this directory run the small cases first. Ring sizes near 29
require hundreds of megabytes. The loop and wide arguments are first
period, last period and maximum path length. The sample invocation
is a smoke test.

~~~sh
g++ -O3 -std=c++20 -march=native chrono.cpp -o /tmp/r30-chrono
/tmp/r30-chrono 16
g++ -O3 -std=c++20 -march=native wide.cpp -o /tmp/r30-wide
/tmp/r30-wide 12 12 16
python3 ray.py
~~~

For an immediate research lead with a tested physical interface, start
with [the alarm bridge](../alarm/README.md) or the
[conditional logspace reduction](../../../research/general/complexity/SWITCH.md).
The search above is secondary.
