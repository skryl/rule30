# A preloaded command at the stationary NAND accumulator

Import `Rule30.QuickLifetimeInput`. The namespace is
`Rule30.Quick.Seven.Life.Preload`.

Two literal cells suffice to supply independent operands at the first
cue. Site 8 holds the accumulator. The complement of site 10 supplies
the command. The next cue reports their NAND at the same site 8.
**There are no writes or interventions in this run.**

The two [cue patterns](../lifetime/README.md) are 10110100 and 01010111 on
sites 1 through 8. The inputs below are encoded by putting `!a,!b` at
sites 9 and 10 respectively. All remaining cells are identical for
a fixed suffix.

| a | b | First cue tick | Second cue tick | Gap | Second site 8 |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 4 | 31 | 27 | 1 |
| 0 | 1 | 4 | 16 | 12 | 1 |
| 1 | 0 | 1 | 16 | 15 | 1 |
| 1 | 1 | 1 | 4 | 3 | 0 |

All four gaps agree with the command interface. In the direct physical
input convention, sites 9 and 10 initially hold `p,q`. Site 8 reads
`!p` at the first cue, `p || q` at the second, and NOR of `p,q` at
the third. The same stationary detectors apply throughout.

## Exact row and proof

Use `encoding.row (p::q::w)` for arbitrary Boolean list `w`.
The two backgrounds agree with those of the lifetime register. The
prefix at sites 1 through 16, low site first, is the integer
`0x7846 | (p << 8) | (q << 9)`. A terminated suffix begins at 17.
The controller starts on phase 8 of its fifteen-tick boundary.

* `physical` fixes the two input positions.
* `starts`, `computes` and `direct` prove the cue and value claims,
  excluding earlier positive-time reports at each step.
* `execute` and `ongoing` read both operands directly from every cue
  row and prove the same delay and NAND rule on every later report.
* `later` shows that the command equals the accumulator after the first
  step. The independent command is supplied once. Further independent
  commands still require another source.

The finite certificates allow both bits at site 17 at every step.
The second cue reaches a verified state of the permanent register.
Lean checks the finite tables in the kernel. To regenerate the tables
and compare physical simulations with several suffixes, run
`python3 -m research quick_lifetime_automatic`.
