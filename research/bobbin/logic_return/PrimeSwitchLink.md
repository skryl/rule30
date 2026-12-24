# Tracing a physical chain of writes

Compare two ordinary Rule 30 evolutions in the frame moving one
site east each tick. Number the rays toward the west. A bit on ray
$j$ updates by XOR with the OR of rays $j-1$ and $j-2$.

[WriteChain.history](../../../Rule30/BobbinLogicTailPrimeEpochSwitchLink.lean)
assumes one differing input pin and no disagreements on the first
two rays. For any later disagreement, it produces a list of actual
writes starting at that pin. Each link advances by one or two rays.

* Before each write the target agrees in both runs. The two incoming
  OR values differ, so one input equals that OR in each run.
* Trace this input back to the beginning of its most recent interval
  of disagreement. The same distinction survives until the next use.
  [Link.mask](../../../Rule30/BobbinLogicTailPrimeEpochSwitchLink.lean)
  shows that both values can invert together. Its output feeds the
  later XOR up to a common sign. The other OR input can also vary.
* [WriteChain.crossing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchCrossing.lean)
  applies when a difference eventually reaches a chosen distance.
  Its first crossing lands there or one ray beyond. A distance of
  $D$ rays from the pin therefore takes at least $\lceil D/2\rceil$
  distinct writes.

This is a causal comparison of two initial states. No bits are
patched during the run. The argument by itself does not establish
that a particular pin reaches arbitrarily far or that one infinite
uninterrupted chain exists.

~~~sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchCrossing
~~~
