# Loom checkpoint

[Forward Loom](../../../research/forward_loom/overview/README.md) is complete in the main tree.
Its Lean theorems give exact empty and marked cyclic tag alarms on
unmodified Queue starts **with auxiliary signals**. The empty alarm
has a unique spacetime location. Every generated letter has a later
reader. Per live relay, one binary choice is made once. Timing uses
three auxiliary wires and the front uses the physical 01 passage.
The arming signal itself already implies the source event. No proof
turns these wires and relays into ordinary Rule 30 cells. A translated
finite pattern alone cannot distinguish the original Queue starts
by [phase recurrence](../../../research/general/cook/README.md).

The local Lean audit covered 78 theorems with standard dependencies.
Six Python tests passed. AVX-512 replay on rules 1,0 with input 1
checked 2,744 passage and collision cells plus 11 activation cells.
It reported the generated marked one at tick 63,761 and empty at
260,372 in the respective modes. From the repository root run

~~~sh
lake build Rule30.ForwardLoom
python3 -m unittest discover -s tests -p test_forward_loom.py
make orbit_fast
python3 forward_loom.py --verify
python3 forward_loom.py --mark 1 --verify
~~~

## Unfinished search for physical wires

These scratch tools concern left-moving columns
`X_i(t) = run x t (i-t)`. Their local law is
`X_i' = X_{i-2} XOR (X_{i-1} OR X_i)`. A zero predecessor
leaves a bit free to hold or toggle. Repeated zero columns might
support the data and timing signals of an activation.

* `diag.cpp` tests the periodic return constraint at separation 2p.
  `diagall.cpp` relaxes it to two blank columns, reverses the recurrence
  and prunes impossible overlapping temporal words. `diagall.txt`
  contains the latter finite enumeration through p = 26.
* `diagentropy.py` finds branching strongly connected components.
  The observed p values were 4, 7, 8, 16, 22 and 24.
  `diagproduct.py` checks successive compatible strips. Surviving
  pairs in that search had only periodic continuations.
* `left.py` explores temporal words along successive blank columns.
  It uses bounded searches. A failed search need not mean that a
  further blank is absent.

Run the following in this directory. The C++ programs use 32-bit
enumeration counters, so keep the argument below 32.

~~~sh
c++ -std=c++20 -O3 diag.cpp -o diag
./diag 23
c++ -std=c++20 -O3 diagall.cpp -o diagall
./diagall 26 > replay.txt
python3 diagentropy.py
python3 diagproduct.py
python3 left.py
~~~

These finite searches have no Lean certificate. A possible next step
is to prove a family of guarded tracks with increasing separation and
relate them to delayed positions on actual Queue bursts. The missing
step is a physical choice that can change later transmissions and
produce an exclusive local alarm. No universality proof follows.
