# Guarded empty contacts

Every simulated command of an arbitrary cyclic tag program now has an
empty-tape test using two ordinary Rule 30 cells on the same moving ray.
The test is exact on genuine launches. **Launch authentication remains
open.** Even the complete empty parse, together with absence of any
outgoing move, can occur in the middle of a write on a nonhalting run.

## Construction

Write each source bit `b` as `0b`. Replace every rule `r` with two rules,
first the empty word and then the encoding of `r`. A live command pops
the guard and then executes the real rule. Every nonempty source tape
thus starts with a zero at a pair boundary. Feed this guarded program to
the high branch of the [generated fork](../fork/README.md). The 12
compiled commands per guarded command give 24 per original step. Every
one of those 24 has a genuine moving parse, a unique next duration and
a successor state on the same installed orbit.

Let `E` be the initial binary age, `P` the strobe period and `j` the
compiled command number at a source boundary. With packed tape `v`,
the genuine strobe is

```text
u = 2^j (2 body(v) + 5) − E
r = 2^j − E
u − r = 2^(j+1) (body(v) + 2)
```

The ray at tap `j+1` flips after every `2^(j+1)` strobes. The guard makes
`body(v)` odd exactly on nonempty tapes. Compare the ray at strobes
`r` and `u`. Equal means empty. A single raw read at `u`, delayed by
`2^(j+1)` if the reference bit is one, gives zero on empty and one on
nonempty. In the nonempty case both choices precede the next compiled
launch at `u + 3·2^j`. Ordinary tick and site are `P·u` and the moving
ray offset plus `P·u`. Neither read changes a cell.

The predicate `Visit` starts at zero and follows durations computed from
the physical moving rows. The equivalence `criterion` uses only this
predicate and the two cells to detect a source halt. Its duration
calculation still uses the existing unbounded moving parser. The
diagnostic edit in `switch` reverses the comparison and `veto` excludes
all live guard parses after that edit. Neither intervention is part of
the execution.

## Why a blind scan fails

At every live, nonempty boundary, the earlier strobe
`5·2^j − E` has the exact empty age. Both versions of the cell test say
empty. The full parser accepts **only** the empty tape at rank `j`,
for every header width, and there is no outgoing Move. Yet this strobe
lies strictly inside a genuine earlier Move. It belongs to no visit.

Take one rule `1` and initial tape `1`. Every source command regenerates
the same tape. At ranks `150 + 24·i`, the false empty contact for the
next boundary occurs between the current and next genuine source launches,
for every `i`. Thus the problem persists indefinitely on one fixed orbit.

There is a second, general obstruction. Fix tap `a`. The entire moving
half-line from that tap eastward has least period **`P·2^(a+1)` ordinary
ticks**. Its endpoint alone forces this period. Every finite window of
moving cells around a genuine visit recurs arbitrarily late at a time
outside the entire visit chain, even with any chosen finite modulus of
tick and site preserved. Take the period for the deeper of the observed
tap and the command rank, and multiply by any sufficiently large
multiple of that modulus. The age retains its exact power-of-two
divisor, hence its rank, while each rank has only one visited time.

This last result rules out authenticating individual visits by a pattern
occurring in a bounded strip at speed one. A copy after a genuine halt is
not by itself a false existential halt. The regenerating example supplies
a false existential halt for the specified empty tests. Stationary signals,
other velocities and observations that use more than a bounded moving
strip remain separate questions.

## Proof and replay

All modules use the prefix `Rule30.CopperGuardSentinel`.

| Module suffix | Main results |
| --- | --- |
| base | `step`, `execute`, `visit` prove the two-command compiler |
| Clock | `pulse`, `pair`, `raw` prove both readings for the binary clock |
| Runtime | `block`, `physical`, `duration` place every command on the mounted run |
| Flag | `changedRay`, `recurs` give the ordinary Rule 30 cells |
| Visit | `command`, `criterion` give authentication by physical Move durations |
| Edit | `switch`, `veto`, `counterfeit` distinguish diagnostic changes from blind reports |
| Mirage | `emptyParse`, `noEdge`, `gap` prove the full false parse inside a Move |
| Example | `falseEmpty` proves the regenerating counterexample for all time |
| Alias | `fullPeriod`, `ordinary` give the sharp physical periods |
| Replica | `replica`, `copies` prove arbitrarily late off-chain copies |

```sh
lake build Rule30.CopperGuardSentinelEdit Rule30.CopperGuardSentinelExample Rule30.CopperGuardSentinelReplica
python3 -m research copper_guard_sentinel
python3 -m unittest discover -s tests -p test_copper_guard_sentinel.py
```

The finite replay checks 5,033 compiled contacts across 840 programs and
inputs, with at most eight source steps per case. It accumulates waits
through the compiled program and independently recomputes boundary ages.
A separate small **unmounted** guarded echo uses the literal header `01`,
period 2 and blank lower half. It checks all 65,536 ordinary updates of
a retained strip, 15 tap antiperiods and four false contacts. When
`orbit_fast` is built, it also cross-checks 32 complete windows against
the native light-cone runner. This small replay does not directly evolve
the much longer mounted execution. The infinite claims use the Lean
proofs above.
