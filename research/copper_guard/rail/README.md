# What the geometric Rail can reveal without arithmetic

The [Rail reader](../../double_relay_bobbin_track/retry_rail/README.md) moves east
one site per tick except for a one-tick hold on a fixed geometric
schedule. It receives generated heads and decides halting using
unbounded arithmetic.

**The path alone cannot replace that arithmetic by a fixed local
detector or by any finite-state observer of the passing cells.**
For every two inputs, their local histories on this path eventually
coincide after a fixed time shift. The result applies to the published
blank-exterior Queue installation.

## Every hold becomes invisible at the relevant offsets

Use the panel's age-zero stream as the master. For an input w let A
be the panel period times its initial launch number. Loading w means
taking the master moving frame at age A. Compare the Rail on w at tick
t with the Rail on the master at tick A+t.

Write G(k) for the hold date entering block k. The observed site is
t−k in that block. From tick G(4A+2r+6) onward, **all sites in the
window of radius r around the observer coincide** with the corresponding
sites on the master path. The proof also allows the aperture to grow
from one full master lag west to half a master lag east.

* When both ticks fall in the same block, the two moving frames
  already agree exactly.
* Otherwise the master has crossed just one hold. Its age is
  G(k)+u with u < A. The two observers inspect rays one cell apart.
  At G(k) every master ray from −2k eastward has reset exactly.
  The new lag and the old lag point well inside the blank part of
  that reset. At most two rays per tick can be lost to the advancing
  edge of the blank region. Both windows therefore read all zeros.

[Reset](../../../Rule30/CopperGuardRail.lean) and
[Window](../../../Rule30/CopperGuardRailWindow.lean) give the effective cutoff
and shared history. [Alias](../../../Rule30/CopperGuardRailAlias.lean)
compares immediate halt and increment forever on the same fixed
eight-rule program. Every fixed local pattern recurring on one also
recurs on the other. This explicit obstruction needs no external
undecidability theorem.

## Finite memory does not suffice

After the computed cutoff, each input starts in some state of a
common finite machine on the master stream. At most m paths can
remain forever disjoint when the machine has m states. Keep one
starting date, initial state and answer for each path in a maximal
disjoint family. Every later entry eventually merges with one of
these representatives. Simulate until a merge, then use the fixed
answer. These finite data are the same for every input.

[Advice](../../../Rule30/CopperGuardRailAdvice.lean) and
[Tail](../../../Rule30/CopperGuardRailTail.lean) cover every acceptance
condition unchanged by dropping finite initial segments of the state
history. This includes arbitrarily late acceptance and the first
positive report recorded by an absorbing state.
[Observer](../../../Rule30/CopperGuardRailObserver.lean) and
[Fixed](../../../Rule30/CopperGuardRailFixed.lean) give a terminating test
with finite advice for two-counter halting, assuming a correct
finite observer in place of Rail. As in
[Guard Suffix](../suffix/README.md), the final contradiction
uses [Dudenhefner, FSCD 2022, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16)
outside Lean.

The observer may be initialized effectively from the input. Its
computable transition may also receive the **master age** A+t.
It only sees the specified neighborhood at each tick. It does not
receive the elapsed time t, the hold schedule as a separate stream,
the initial date A on demand or an unbounded counter. The published
Rail reader uses information outside this class.

```sh
lake build Rule30.CopperGuardRailFixed
```
