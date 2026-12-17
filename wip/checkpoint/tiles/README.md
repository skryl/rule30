# Research checkpoint on periodic relay tiles

The last completed proof is [Perch](../../../research/compass/perch/README.md). It
establishes two short words at the selected Queue tap on genuine
visits and proves false positives at arbitrarily late candidate
strobes. The drafts here seek a way to qualify an alarm intrinsically.
They contain finite searches and a heuristic velocity screen. They
supply no new Lean theorem or cyclic tag halt detector.

## Effective interface

In the frame moving right, a pair presents its first bit A and its OR
Y to lower rays. Encode 00, 01 and 11 as 0, 1 and 2. The next lower
bit B updates by XOR with Y, so the next interface is (B, B OR A).
This gives a graph on periodic temporal words. Extending one ray with
a chosen initial bit uses a prefix XOR of Y. Odd parity doubles the
period of the new bit.

A finite disturbance against a common periodic upper drive cannot give
an isolated output pulse ending later than the disturbance. After the
last disturbance both finite strips evolve by the same periodically
repeated permutations, so any later output difference recurs. This
argument requires the entire effective upper interface to agree from
then on. Continuous changes and longer output periods remain options.

## Reproducing the searches

Run from this directory. The saved text files are numerical data.

```sh
g++ -O3 rings.cpp -o rings
./rings 17 > rings.out
python3 carriers.py
python3 link.py
g++ -O3 speed.cpp -o speed
./speed 2500 500 < states.txt
g++ -O3 relay.cpp -o relay
./relay > relo
python3 checkrelay.py
g++ -O3 pass.cpp -o pass
grep '^pair' relo | ./pass
g++ -O3 liftsearch.cpp -o liftsearch
awk '{print $4}' rings.out | ./liftsearch
```

* The ring enumeration found 272 pairs at width 26 with distinct
  states and the same periodic interface. Their period was 17.
  `hidden.py` and `lift.py` separate ideal trit commands from actual
  upper extensions. An arbitrary forced command is only a trial.
* `alt.cpp`, `mini.cpp`, `loss.cpp` and `liftsearch.cpp` include
  `pass.cpp`. For the period-34 lift of the ring 0x1ca53f4, the search
  found 102 drops to period 17 and no return path closing those drops.
  Use `./mini 26 34 0x1ca53f4` or `./loss 26 34 0x1ca53f4` after
  compilation. The Python versions can be expensive.
* `sentry_columns.cpp` and `st.py` test period-20 continuations of
  [Sentry](../../../research/watch_head/sentry/README.md). The longest column path
  recorded by the C++ search reached depth 439. This does not bound
  silent trajectories with growing temporal periods.
* `orbit.cpp`, `linear.py` and `bcg.py` are separate small-block
  searches for additive pulse propagation.

## Last direction

The period-17 graph admits transitions from component 25 to 24 to 23
in the numbering of `rings.out` starting at zero. The velocity screen
suggested westward motion on the first two and eastward motion on the
third. **The screen randomizes the unknown high bits of a clipped
window.** It can overwrite known high bits when the displacement r
is negative. Its numbers are heuristic leads only. A first next step
is to check these signs on unedited full cones and seek a finite
invariant for every incoming extension at the two joins.

If opposite displacements can be composed, try an always-armed fixed
station for the first zero of a running balance on cyclic tag inputs.
The velocity bounds, the absence of unrelated hits, and a genuine
source coupling are all missing.
