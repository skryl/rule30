# A stationary trit with a physical arithmetic return

The [trit controller](../three/README.md) can leave its station, run a
five-state device, control an arbitrary-width subtraction, and use the
**written** leading digit and wrap to select its next trit at the original
sites. Any mixture of arithmetic instructions and the three ordinary
404-tick keys runs on one Rule 30 trajectory.

`Rule30.DoubleTapeThreeOrbit` imports the proofs. Names below are in
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three`.

## Two transfers

The trit occupies the same two observations used by ordinary key
instructions. In particular the low state site is −2. `Cards.release`
converts states 0, 1 and 2 into distinct packet labels 0, 4 and 3 in
39 ticks, beginning at site −20. Its three 13-tick commands are 416247,
366066 and 157879.

The reverse transfer `Cards.send` starts at packet site 0. Commands
383901, 143869 and 316058 expand the packets in 39 ticks at site −18.
The next 404 ticks use a period-101 background and the value 307 on
sites −28 through −19, low bit first. Both parts of the trit invariant
return at the same station. Each transfer accepts an arbitrary saved
continuation. `Cards.decode` prepends a ten-command device and thereby
realizes **all 243 functions** from five packet labels to three trits in
573 ticks, moving the origin 60 cells west.

## Arithmetic instruction

Let D be the cost of a five-state device in 13-tick commands. Write the
operand as L + 4^(k+1) H, with 0 ≤ L < 4^(k+1) and 0 ≤ H < 4.
[Physical subtraction](../../two/five_pass/README.md) inserts a zero digit below H.
The device acts on the released trit. An arbitrary Boolean function of its
result selects hold or subtract one. An independent table maps the
written leading digit and wrap to the next trit.

The smallest countdown n above the supplied minimum satisfying
8k + 6D ≤ 381 + 12928n suffices. The total cost is
T = 7153 + 142208n + 7D ticks and exactly T cells of fresh lower tape.
Here are the checkpoints relative to instruction entry, with
P = 381 + 12928n − 8k − 6D.

| Tick | First site | Observation |
|---:|---:|---|
| 39 | −20 | Released packet |
| 39 + 13D | −20 − 6D | Device output |
| 171 + 13D | −78 − 6D | Hold bit and guard |
| 171 + 13D + P | −78 − 6D − P | Launch |
| T − 612 | 78 | Written nine-cell word |
| T − 573 | 60 | Five-way answer |
| T − 443 | 0 | Selected packet |
| T | −2 | Returned trit |

`Debit.send` and `Debit.Trace.result` connect the actual arithmetic and
packets to the returned trit. `Cycle.execute` and `Cycle.periodic` extend
this to infinite instruction streams. An ultimately periodic stream
admits an ultimately periodic input exterior. The right carrier is blank
from site 22. All inputs share the lower tape.

## Repeated causal test

Choose H = 1 and L = 0. Accept label 0 for hold and send the written
packet to trit 1 on label 0 or trit 2 otherwise. Alternate this instruction
with key 0, a trit rotation. Starting from trit 0, the successive states
are 0 → 1 → 2 → 2 → 0. Constant k up to 47 fits a 7557-tick
arithmetic-plus-rotation cycle on a periodic exterior. The two possible
inputs to this orbit differ initially only at site −2.

At T − 612 the wrap and high bit at sites 78 and 81 are both zero.
Toggling only the low bit at 84 then reverses the classification
(`Debit.sensitive`). `Orbit.Node.lasting` proves that **every later**
arithmetic instruction receives the opposite phase and writes a different
full quantity. The widths and countdowns may vary arbitrarily between
instructions. Ordinary execution requires no edit.

A fixed arithmetic instruction has at most two successors
(`Debit.range`). The other instructions can preserve all three trits.
Fresh operands come from the common tape. Reusing both unbounded
post-subtraction quantities remains open. For any chosen upper bound
on instruction duration, the [guarded version](../three_signal/README.md)
excludes spurious detector hits throughout every arithmetic interval.

## Replay

`double_tape_three_cycle.py` implements the two packet transfers and the
special case of a device built from a word of binary permutation queries.
It samples all digit openings and closings and both trit observations
on one exact cone. Its optional edit is indexed by instruction.

```python
from research.double_tape.three_cycle.double_tape_three_cycle import Debit, replay

program = (Debit(0, 0, 1), 0, Debit(47, 0, 1), 0)
assert [r.after for r in replay(program)] == [1, 2, 2, 0]
assert [r.after for r in replay(program, edit=0)] == [2, 0, 1, 2]
```

```sh
lake build Rule30.DoubleTapeThreeOrbit
python3 -m unittest discover -s tests -p test_double_tape_three_cycle.py -v
```

The longer orbit checks use `orbit_fast` and `preload_fast`.
