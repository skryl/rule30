# A second lookup from the first result

[Selector](../crest_selector/README.md) sends one pulse through a
finite list of independent packets. An alternative 49-cell receiver
performs two successive lookups. Both run on the same unmodified
Rule 30 evolution. Writing J(a,b,s) for the entry of (a,b) indexed by
bit s, the answers are

    s = (number of ones in w) modulo 2
    r = J(a,b,s)
    z = J(c,d,r)

The last lookup acts directly on the generated bit r. The circuit
has fixed depth. There is no proof here of an indefinitely repeating
lookup or a fixed local halt alarm. As in Selector, an observer uses
the data-dependent time T = 68 + 435|w| + 17(number of ones in w).

## Cells and diagnostics

The patch begins at −19 and has length 283 + 510|w|. The right tail
has period 26, the left tail is zero. Each bit of w affects just its
own 510-cell interval. The entire second instruction (c,d) changes
only the first two sites −19 and −18, with all four assignments
giving distinct rows. The first pair (a,b) selects a packet from a
fixed small table. Orientation depends only on the length of w.

| Tick | Site | Value |
|---|---|---|
| T | T − 15 | s |
| T | T + 11 | a |
| T | T + 29 | b |
| T + 43 | T + 24 | 1 − d |
| T + 43 | T + 25 | (1 − d) XOR c |
| T + 43 | T + 26 | r |
| T + 44 | T + 25 | z |

The final update uses the three preceding cells. When r is zero,
the center cell participates in that update and the answer is c.
When r is one, the center cell is masked and the answer is d.

Three separate one-site diagnostics are proved. Flipping s at T
exchanges the first answer to J(a,b,1−s). No claim is made about
the other two cells of the second lookup after this perturbation.
Flipping only r at T + 43 exchanges the final answer to J(c,d,1−r).
Flipping only the center cell of the last update changes the result
exactly when r is zero. Suppressing the initial launch at site
119 + 510|w| gives a AND b at the first answer sample.

## Proof and replay

The seven CompassBellCrestSelectorNext modules prove the contact
on the actual finite encoding and both ordinary Rule 30 outputs.
The period-34 clock derives s from propagation time. Twenty possible
19-bit prefixes above the receiver cover the arrival seam. A finite
case split on additional high bits is checked by the Lean kernel.
The second update follows from the local rule.

    python -m research compass_bell_crest_selector_next 1011 1 0 0 1
    python -m research compass_bell_crest_selector_next 1010 1 0 0 1

The first run reads r = 0 at time 1902, so the next tick reads c.
The second reads r = 1 at time 1885, so the next tick reads d.
The replay verifies all reached cells using full orbits and reruns
the three diagnostics independently.
