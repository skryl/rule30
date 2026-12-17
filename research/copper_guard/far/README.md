# Why an eastern Wicket station needs a range promise

[Stamp](../stamp/README.md) places the gate a bounded distance
west of its observer. Now let that distance be unbounded, even
keeping one common western phase, one fixed eastern exterior and
only finite changes to the row between them. There are two different
obstructions.

## Causal contact

Suppose a test makes a report at time t. The observation can include
arbitrary memory and time information. It can even depend on the
entire history of the half-line to the east of some finite cutoff.
The cutoff may depend on the report. The gate position is unknown.

[Counterfeit](../../../Rule30/CopperGuardFarContact.lean) places a releasing
Wicket farther west than this history can see. Its low occurs at
tick zero. The test still reports, strictly before the low could
have reached the station. Raise the low bit and the test still
reports. This construction works at every distance beyond the
required separation, in the chosen residue class modulo 143.

Thus no test that ever reports can require physical arrival from
the unknown gate on all these inputs. This needs no assumption
about long waits. It also rules out requiring a single-cell veto
of every immediate-release report.

## Reporting only after a low

Drop the travel time requirement. Ask only that no report precede
the first low and that every releasing row get a report eventually.
Then a test exists **if and only if there is a uniform finite deadline
for every Wicket to go low**.

[Mirror](../../../Rule30/CopperGuardFarMirror.lean) reproduces any history
ending at t with a gate farther west that survives through t,
provided such a wait exists anywhere. The two light cones are
disjoint. Thus even one sound report at t implies that all gates,
including those with infinite arbitrary eastern continuations, go
low by t. Conversely, if a uniform deadline exists, reporting at
that deadline satisfies the specification.

[Uniform](../../../Rule30/CopperGuardFarUniform.lean) applies the compactness
criterion to show that this is equivalent to the absence of a
forever waiting row with any continuation. That question remains
open. These theorems concern the time of a report. They do not
exclude every test required only to recognize eventual release.

## What still travels

The genuine first low and a diagnostic copy with that bit raised
first differ at each eastern site i exactly **i−a−3** ticks later.
Every intervening and farther eastern cell may initially be arbitrary.
[Travel](../../../Rule30/CopperGuardFarTravel.lean) also supplies two ordinary
initial rows giving the same comparison. Detection by comparing
two runs would require a second reference.

For a known range N the [Stamp test](../../../Rule30/CopperGuardFarRange.lean)
uses only i−1 and i and completes N+19 ticks after the low. At
distance N every test responding to the single-bit veto must wait
at least N−4 ticks, even given the whole half-line starting at i−1.

```sh
lake build Rule30.CopperGuardFarRange
```
