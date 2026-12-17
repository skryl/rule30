# A sound alarm on arbitrary cyclic tag programs

For **every** program and finite input, the [Mount](../mount/README.md)
installation can keep the original Binary Queue program, the original
input and every actual moving parse. A parallel alarm watches for
`00` at site 2 or `0011` at sites −2 through 1. Check every tick
starting at initialization.

**The detector never reports a nonhalting computation.** Its exact
limitation is known. It reports a halt if and only if the queue empties
and every word actually appended has length divisible by the number
of phases. Passing an odd-length rule on a low, for example, does not
append anything and cannot by itself suppress the alarm.

The [proof](../../../Rule30/FlareMountPartial.lean) covers every moving command,
even those after the first misaligned write. Each visited row has a unique
tape parse. Both detectors stay silent up to and including any reached
command. When enabled, the delayed pulse reaches site 2 exactly 39 ticks
after 572L, where L comes from the width of the alarm field. A pulse
is prepared at installation. This is a one-sided result for arbitrary
programs and gives full certificates for a decidable family.

## What is checked

For the alarm alone, replace each misaligned rule with one full
cycle of ones. Leave all other rules unchanged. This
[proxy program](../../../Rule30/FlareMountProxy.lean) admits the Forest
graph analysis. A substituted rule can always reach its own phase
again, whatever the current width. Hence an enabled pulse implies
that no substituted rule was ever executed on a high. The
[two executions](../../../Rule30/FlareMountSafe.lean) then agree at every
step. Conversely, when all executed writes are aligned, any halt
of the original program is also a halt of the proxy.

## When is the alarm complete on every input?

For each misaligned phase i try a high at i followed by an
arbitrary tail. Completeness on all inputs is equivalent to
nontermination on every such tail. In one direction, every bad
contact is such a configuration. In the other, i leading zeros can
bring the machine to that exact configuration. This is an
[exact characterization](../../../Rule30/FlareMountCone.lean).
It need not be easy to check.

A [finite sufficient test](../../../Rule30/FlareMountRobust.lean) finds a set
of marked phases containing all misaligned phases. For every marked
phase and **every rotation**, its appendant must contain at least one
high landing on a marked phase. Each generation then contains another
marked high. One can start with all phases and discard failures until
the set stabilizes.

Consider the three appendants `1111, 100, ε`. Phase zero is marked.
Its four highs cover all three rotations. On both of these inputs
the original tape is wholly consumed before the decisive command.

| Input | First generated tape | Next phase | Result |
| --- | --- | ---: | --- |
| 01 | 100 | 2 | Empty at command 5 |
| 010 | 100 | 0 | Writes 1111 and never empties |

The [examples and certificate](../../../Rule30/FlareMountCases.lean) use
ordinary Rule 30 with a fixed period-143 left exterior and blank east.
The original table still contains its four-bit rule. The construction
does not predict when a misaligned write will occur on a live run.

## Arbitrarily late missed halts

For `0, ε`, take 2n zeros followed by a high. At command 2n
the sole remaining high writes one low. The tape empties two
commands later and the station stays quiet forever. For n = 0
the moving reader sees the low at tick 20 and the empty tape at
tick 44. The control input `0` empties at tick 12 and reports
at 44,083.

```sh
lake build Rule30.FlareMountCases
make orbit_fast
python3 -m research flare_partial 1
python3 -m research flare_partial 0
python3 -m unittest discover -s tests -p 'test_flare_partial.py'
```

The replay tool checks small patches. The three-phase certificate
uses an exponentially large delay and is verified symbolically.
The test suite independently enumerates 1,519 pairs of two-rule
programs and words. It compares the alarm mask to a literal queue
that rejects on the first misaligned write. A negative answer from
the sufficient coverage test alone does not establish incompleteness.
