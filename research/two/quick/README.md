# Three stationary loops on the one-bit mixer

The [mixer and rail](../../quick/islands/README.md) give an autonomous Rule 30
simulation of a fixed 14-label two-counter program on all natural
inputs. Its three loops transfer X into Y, restore X from Y, and
drain X while computing parity. The first decision and every subsequent
debit occur at fixed sites. A single column reports either answer,
including the run that reaches the nonhalting sink.

## Machine

The first instruction tests and decrements Y. The positive arm restores
that unit, then pays three increments of Y per decrement of X. The zero
arm pays one. At X exhaustion the machine moves every unit of Y back
to X. It then decrements X to zero while toggling a bit of finite
control. Even parity halts. Odd parity enters an infinite loop on zero.

With initial counters `x,y`, the restored X is `x` on the zero arm
and `3*x+y` otherwise. Thus the program halts iff `x+y` is even.
[TwoQuickProgram](../../../Rule30/TwoQuickProgram.lean) gives the instruction table.
[TwoQuickSimulation](../../../Rule30/TwoQuickSimulation.lean) proves
`Rule30.Two.Quick.correct` by a simulation with positive duration for
each individual INC and DEC and no earlier detector hit.

## Physical encoding

Let `M=x+max(y−1,0)` and `B=2*x+1`. A slot takes 240 ordinary ticks.
Write `T` for a silent toggle, `H` for a silent hold, and `?` for a
zero test of the stored bit. The rail holds the following finite string.
The first letter `g` is `T` exactly when Y starts at zero.

```
g  (TT)^x H  (TT)^M (THT)^B H  T^(B+M) ?
```

The [encoding](../../../Rule30/TwoQuickBoard.lean) uses
`L=8+13*x+3*max(y−1,0)` slots, a patch of `26+4290*L` cells, a
fixed left period of 2145, and a blank right tail. After installation,
Rule 30 runs without a scheduler or additional writes.

At slot boundaries sites 7 and 9 both carry the live mode. The first
X test and all later X tests use site 0 after 11 ticks. The [Y
test](../../../Rule30/TwoQuickBank.lean) reads site 0 after 11 ticks, or
site 0 after 251 ticks AND the mode at the start. A positive Y unit
uses two or three slots. On the slow arm, the bonus fields are dormant
and the zero exit includes their wait and the first `B` countdown
slots. On the fast arm these intervals execute real extra instructions.
An unbounded common countdown of length `M` follows in either case.

## All-time observation and interventions

[TwoQuickPulse](../../../Rule30/TwoQuickPulse.lean) proves that the only possible
occurrence of `00001` at sites 1 through 5 is at `D=240*(L−1)+77`.
[TwoQuickSignal](../../../Rule30/TwoQuickSignal.lean) specializes the
[stationary columns](../../quick/islands_signal/README.md) to this machine.

* Site 1 has exactly one `11100` header, starting at `D−4`. The bit at
  `D+1` is one for halt and zero for the infinite sink.
* Site 2 shows `10100` ending at `D` iff the machine halts. It never
  shows this word at any other time.
* Inverting only site 7 at sub-tick 60 of any silent slot changes
  exactly one bit in the entire site-1 trace, the reply at `D+1`.
  These interventions are diagnostics. The ordinary computation has none.

[TwoQuickBranch](../../../Rule30/TwoQuickBranch.lean) proves more for the first
such edit at tick 60. The edited row enters a valid opposite transfer
arm. After `i≤x` transfers the two runs have identical X and a Y
difference of `2*i+1`. Their physical Y tests disagree throughout
the `B` bonus fields. The slow arm is waiting after its first zero
test there. In the common countdown each late X debit independently
admits a one-site edit with a reversed final answer.

The scope is one program with a prepared unary supply. The mode and
parity are live. The finite input rail fixes the lengths of the banks
and the final query position. This leaves a reusable general instruction
dispatcher and unbounded fresh register storage open.

## Checks

```sh
lake build Rule30.TwoQuickBranch
python -m unittest discover -s tests -p test_two_quick.py
python -m research two_quick 2 0
```

The Python checks sample complete forward cones, compare each positive
and zero exit against a separate unit-instruction interpreter, and
scan both temporal words at every tick. For `2 0` the ordinary
pulse is at 7997 and site 1 answers one at 7998. The gate edit
produces a zero reply at 7998 and no pulse.
