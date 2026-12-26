# A computed decision selects a continuing clock

The five-rule binary source can form the **same fresh population**
on two inputs and then put it under different autonomous clocks.
One clock repeats four nonconstant write phases. The other adds
a high label per marker every three sweeps. The clock selection
needs one fixed installation, independent of how long it runs.

The same steering device has a second use. It can restore the
unary operand and finite control, letting a remembered decision
select another arithmetic instruction even after the operands agree.

## Two charges and a read

The [strip](../../../Rule30/BobbinLogicTailTrioSteering.lean) has
two labels in its short form and seven in its charged form.
The two phase histories below pass through it unchanged.

| Entering phases | Before | After |
|---|---|---|
| 023444441 | 20 | 3323331 |
| 30 | 3323331 | 20 |

In [Reissue](../../../Rule30/BobbinLogicTailTrioReissue.lean) the
first arithmetic instruction extracts the low digit from 5x+3
or 5x+1. Both paths charge the strip, reset it, then charge it
again. The 1 path resets it a second time. The same instruction
forms a new quantity y from x. Both paths can choose any
multiplier that is a product of powers of 2, 3 and 5 plus an
arbitrary nonnegative bias, with the duration sized for both.

At this point the newly formed unary operand is 5y+3 on either
path. Over 36 sweeps it becomes y copies of the high label 2.
While the operand is being decoded, the strip receives phase 4
on each sweep and grows. Here exponents count copies.

| Low digit | Before decoding | After decoding | Next ten phases at the strip |
|---|---|---|---|
| 3 | 3323331 | 1¹¹ 4 1 | 0014433000 |
| 1 | 20 | 1¹² 2 1¹² 0 | 0001010020 |

[Echo](../../../Rule30/BobbinLogicTailTrioEcho.lean) uses two
fixed words around this field. The aged strips give different
exit histories, respectively 0111434000 and 0001122220. The
difference reaches the selector through the rear cursor. Both
strips disappear during this read. It leaves all y copies at the
front and puts the chosen continuation after them at a chosen
rear phase. The proofs check the phases from the whole queue.

## Continuing indefinitely or resuming arithmetic

In [Fork](../../../Rule30/BobbinLogicTailTrioFork.lean), the
example called `modes` computes y = 2x+1 for both digits.
At sweep 346 the rear phase is 4. The 1 path has produced a
[Gear](../../../Rule30/ForwardLoomBobbinGearData.lean) trailer.
The 3 path leaves the markers on their own.

* The trailer issues phases 4, 2, 0, 0. The y copies pass through
  labels 2, 0, 2, 1 and return to 2. After four sweeps the trailer
  has returned too.
* Without the trailer, the phase stays at 4. Each 2 becomes 0,
  then 4, then 12. A 1 stays a 1. After 3t sweeps each marker has
  written t new labels.

For the other use, a different fixed pair of continuations
rebuilds the next finite control around the operand. The theorem
`sameInput` starts from 25z+3 or 25z+1. At sweep 401 the
operand is 10z+1 on both routes. Its next low digit is 1 and
its next quotient is 2z. The restored control chooses the scale.
At sweep 901 the two new operands are 4z+1 and 6z+3.

## Steering an independent counter

[Toggle](../../../Rule30/BobbinLogicTailTrioToggle.lean) instead
leaves a separate counter unchanged through an arithmetic prefix.
The exposed strip selects both flanks and the cursor of the
surviving counter in nine sweeps. Here the two paths close at
001243400 and 000122224.

[Motion](../../../Rule30/BobbinLogicTailTrioMotion.lean) shows
that operands 8 and 3 passing through the same two arithmetic
instructions select the recurring trailer and the growing regime
respectively at sweep 309. The separate counter can have any size.
The binary source exhausts exactly when growth is selected and
that counter is empty.

## Independent binary checks

The replays apply the usual five appendants throughout.
Equal substrings of the queue are shared for execution.
The initial lengths below count the complete unshared inputs.
Each pair starts the recurring regime with 13 markers and is
checked 36 sweeps later, including the rear phase and every high.

| Input | Counter origin | Sweeps | Initial bits | Commands | Final highs |
|---|---|---:|---:|---:|---:|
| 8 | Separate | 345 | 270,172,399,600 | 29,327,637,165,275 | 1,847 |
| 3 | Separate | 345 | 270,172,399,425 | 29,325,682,968,109 | 169 |
| 31 | Generated | 382 | 167,205,476,199,725 | 586,812,044,357,045 | 1,847 |
| 33 | Generated | 382 | 167,205,476,199,795 | 560,961,027,845,524 | 169 |

The proofs of recurring activity have no cutoff. The two
permanent modes do not yet make another arbitrary decision.
The arithmetic route that does make more decisions consumes
a finite selector supply. These are source results. The
transfer to one Rule 30 trajectory and an intrinsic physical
halt signal remain open.

~~~sh
lake build Rule30.BobbinLogicTailTrioFork
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_motion
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_motion --operand 8
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_motion --operand 3
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_echo --operand 31
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_echo --operand 33
~~~
