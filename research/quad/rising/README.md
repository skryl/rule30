# Transfers at increasing Rule 30 addresses

On the [272-tick parity machine](../parity/README.md), consider the input
a as bits starting at site 2. Choose r at least 8 with the initial
row blank to its right. A choice that always works is r = a + 8.
Define the offsets

```text
D(n) = 2 ^ (r + 272(2n+2) + 514)
```

At stage n the source site is D(n) + 8. The receiving site is
D(n+1) + 8. A single change at the source **reverses the value at
the receiving site and the detector there**. Restoring only the
receiving value restores the detector outcome. This holds at every
stage of one ordinary orbit, with each test performed in a separate
copy.

The detector is the same 27-site pattern translated by D(n+1).
It agrees with a particular read of the original stationary detector.
The addresses and delays are very large. These are exact recurrences
from a blank half-line, proved in Lean.

## Schedule

For each n choose i equal to 2n+1 or 2n+2 according to
`Parity.Choice.Link.joint`. Let T = 272 i + 1, the time of the
corresponding stationary read. The transfer takes either one or two
local ticks k followed by another d ticks to the read, with d equal
to 7 or 11. The two possible values of d distinguish the silent and
reporting cases. Put D = D(n) and E = D(n+1).

| Time | Ordinary observation |
| --- | --- |
| D + T − k − d | Site D + 8 has the same bit as site 8 at T − k − d. |
| E + T − d | Site E + 8 holds zero. |
| E + T | Site E + 1 agrees with site 1 at T. The detector centered at the new location reports exactly on a one. |

At the first observation change only site D + 8. Evolve normally.
The second observation now gives one and the third gives the opposite
detector result. More generally, if the first value was c, setting
it to p makes the second value c XOR p. Setting the second value
to q in either history makes the detector output b XOR q for b the
ordinary outcome. These comparisons never enter the ordinary run.

The receiving address E + 8 becomes the next source address. The next
source observation occurs 259 to 808 ticks after the detector at E + T.
This is an indefinite sequence of direct transfers with increasing
addresses. The proof does not establish that a perturbation survives
through the revisit and into the following transfer. It also leaves
open a direct test from unbounded addresses at the original detector.

## Why the receiver sees the change

On a row blank above r, the moving right edge advances by one site
per tick. For each m, the m sites immediately behind that edge recur
after 2^m ticks, as proved by `Cascade.prefix_period`. The selected
exponent leaves 512 sites of margin at the first observation. Editing
one site preserves the blank bound. The same recurrence therefore
applies to either value of the edit. The second offset is 2^544 times
the first. Advancing by E − D moves both copies to the new address
with the required region intact. The remaining local transfer then
uses the site-8 result on both copies.

Import `Rule30.Quad.RisingSchedule`. Names below are relative to
`Rule30.Quad.Rising`.

| Theorem | Content |
| --- | --- |
| `shifted`, `travel` | Right-edge recurrence at one or many delays |
| `align`, `arrive`, `restore` | Arbitrary first and second values and the detector |
| `direct` | Isolated source toggle and optional receiver restoration |
| `loads`, `route` | Every input and an explicit finite transfer on the original row |
| `indefinitely` | Increasing addresses, the same site on the next stage, and revisit times |
