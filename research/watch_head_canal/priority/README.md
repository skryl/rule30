# First of two phase-zero candidates

Take the cyclic program `("1", "")` with phase 0 marked. The detector
reads `01` at absolute sites 0 and 1 on every tick. A single layout
covers all four tapes `a0b`. The first marked head can occur at the
first command, at the third command, or never.

| Tape | First marked command, indexed from 0 | First detector tick |
|---|---|---|
| `000` | Never | Never |
| `001` | 2 | `583+129n` |
| `100` | 0 | `297+129n` |
| `101` | 0 | `297+129n` |

For any fixed separation `n ≥ 0`, write `p = 41n`. The western medium,
48-site spacer, header, right tail and every other initial site agree
across all four tapes except for exactly two independently writable
sites. At `p+60` the bit equals `!a`. At `p+49` it equals `b`. These
are Queue taps 1 and 7. The row is obtained from a single fixed moving
seed `0x8131` at twice the usual Queue launch age and the fixed spacer
`0x5f50982f329c`. Its equivalent literal layout needs only two bit
assignments. The encoder never determines which candidate will win.

If the initial command sees zero, both continuations take 3 and then
24 strobes through phases 0 and 1. Each strobe lasts two ticks. This
returns to phase 0 at tick 54 with the second candidate at `p+103`.
The genuine moving head is then read before using its 192- or
3136-strobe duration. If the initial command sees one, it takes
3073 strobes and is still in progress at tick 54. The same physical
site at tick 54 then has no effect on the alarm. For every `n ≤ 44`,
both positive alarm times precede completion of the first enabled
appending command.

## Causal checks

Choose any starting tape. Set the initial cells `p+60` and `p+49`
to `u` and `v`, respectively. Optionally set `p+103` to `w` at tick
54. The exact truth table for eventual detection is

```text
!u || (v && w)
```

Ordinary evolution has `u = !a` and `v = w = b`. Removing the first
mark exposes the second if present. Changing the second tap at tick
54 suppresses a late positive. It leaves every early positive and
its exact timing unchanged. Forcing the second tap high on an
initially absent second bit is insufficient to create a signal.
This last dependence on input history differs from the single
candidate in [Common](../common/README.md).

The recurring receiver tests actual evolving cells every thirteen
ticks starting at tick 4. With `n = 13m` it rejects exactly
`22+129m` or `44+129m` times before its first positive at the
absolute detector. On `000` it continues rejecting forever. The
packet first arrives seven ticks after that positive test. This
receiver requires no externally supplied schedule.

## Verification

```sh
python -m research watch_head_canal_priority 13 --diagnostic --backend python
python -m unittest discover -s tests -p test_watch_head_canal_priority.py
```

At separation 13 the positive detector times are 1974 and 2260.
The Lean entry point is `Rule30.WatchHeadCanalPriorityDecision`. In
the Canal.Priority namespace, `physical`, `focus`, `firstHead`,
`visits`, `secondHead`, `exact`, `priority`, `independent`,
`requestTime`, `noRequest`, `firstBeforeWrite` and `nextBeforeWrite`
give the installation, semantics, diagnostics and timing.

The marked program and shape are fixed. This result handles two
possible candidate indices. There are no earlier nonempty appends
before either first mark. Extending the layout to an unbounded
number of independent Queue candidates remains open.
