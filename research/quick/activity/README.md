# A guaranteed transfer in every seventeen rounds

The [eight-tick register](../clock/README.md) reads a changing input and
writes two copies of the answer. For **every valid initial word** and
**every starting round**, a bit from site 4 must reach the two register
cells within the next seventeen rounds. The word can keep growing.
The clock never needs to restart.

## Watch a transfer

At the start of a round read sites 1 through 5 as `q q A B C`. Let
`R = B OR C`. A transfer occurs when `q = 1`, `A = 0` and `R = 1`.
The ordinary gate writes `NAND(q, NOT A AND NOT B AND C)`. At a
transfer this is exactly `B`. The following times are relative to
that round's start.

| Tick | Physical reading |
| ---: | --- |
| 0 | Site 4 holds B. |
| 4 | Site 2 holds B. |
| 6 | Sites −1 through 1 read `111`. This is the sum detector. |
| 7 | Sites 0 through 2 read `00B`. A zero is a NAND alarm. |
| 8 | Sites 1 and 2 both hold B. The next gate uses this register. |

The timing is causal. In a separate copy, replace only site 2 at
tick 4 with either bit. The sum still fires. The NAND alarm and the
next register now follow the supplied bit. Both copies satisfy the
same full-row invariant at tick 8. In particular, every later window
on either trajectory still contains a transfer. The ordinary
computation needs no edits.

## Two sharp bounds

The sum signal at offset 6 is `q AND (A XOR R)`. It also fires for
the other enabled input pair `A = 1, R = 0`. The three-cell pattern
cannot occur at any other phase.

* Every **17 rounds** contain a transfer and therefore a high sum.
  The hexadecimal input `4CB3F1163` starts with 16 low sums.
  Its first signal is at tick 134. Site 4 at tick 128 is zero,
  site 2 receives it at tick 132, and both registers are zero at 136.
* Every **9 rounds** contain a low sum. Input `95AEBB` starts with
  eight high sums at ticks 6, 14, …, 62. The sum is low at tick 70.

These are bounds on the **sum channel**. The separate NAND alarm `000`
at sites 0 through 2 has no such proved upper bound on its waiting time.
The transfer theorem does not prescribe the successive values of B.

## Reproduce the result

```sh
make orbit_fast
python3 -m research quick_activity --check
python3 -m research quick_activity --flip 16
python3 -m research quick_activity 0x95aebb --rounds 12
lake build Rule30.QuickTransfer
```

The physical replay uses the AVX-512, AVX2 or scalar orbit runner.
The optional comparison flips the sample at tick 132 immediately
after it is read. The `--check` calculation separately rules out the
two forbidden spacetime patterns. It processes 8,192 candidate patterns
in parallel using integer bit operations.

## Why a finite check covers every word

Assume there are seventeen consecutive rounds with no transfer. Start
the argument at the first round of that window. At each tick, keep all
13-cell patterns compatible with the fixed clock. At round boundaries
also require validity and the absence of the transfer. Leave every other
cell unrestricted.

A pair of adjacent ticks must agree on the eleven interior updates.
Use this condition to rule out patterns, first going backwards through
time and then forwards. Move the strip two sites right. Keep all
restrictions on the overlap and allow any values in the new sites.
At the strip covering sites 24 through 36, the set for tick 29 is
empty. The same check for nine high sums moves four sites per pass.
It fails at tick 12 on sites 12 through 24.

Every step preserves the actual pattern of any compatible orbit. Even
if the check allows combinations that no real orbit could produce,
an empty set excludes all real orbits. No length bound on the word or
guesses about the cells outside the strip enter this argument.

| Lean source | What the kernel checks |
| --- | --- |
| [StripBits](../../../Rule30/StripBits.lean) | Bitset operations on all 13-bit words. |
| [StripStep](../../../Rule30/StripStep.lean) | Both directions of the eleven Rule 30 updates. |
| [StripSearch](../../../Rule30/StripSearch.lean) | Every real spacetime strip survives each pass. |
| [StripClock](../../../Rule30/StripClock.lean) | The two finite contradictions by `decide +kernel`. |
| [QuickActivity](../../../Rule30/QuickActivity.lean) | `Ready.ongoing` and `sharp` connect the checks to the physical detector on every round. |
| [QuickTransfer](../../../Rule30/QuickTransfer.lean) | `Ready.recurring` proves the actual read, the two writes and the one-site comparisons. |
