# A target gated by any number of raw switches

[Trigger two pulses](https://rule30.computer/#circuits?demo=programs&mode=pulses&word=11)

Set a target bit at site 0. Put independent control bits at sites 1, 3,
5 and so on, leaving the even spacers zero. A pulse bit starts much
farther to the right. At its appointed tick it toggles the target only
when every control was initially zero.

A single initial row can carry **any finite number of controls and pulse
bits**. Each pulse uses one physical site. Its position depends on the
sizes of the registers and the pulse index. Neither the chosen controls
nor the target value affect that position.

## Try two pulses

Run `python -m research pulses` for exhaustive checks of small examples. For two
controls and two pulses, times 4 and 36 work for every input and command
combination. The initial sites are

| Site | 0 | 1 | 2 | 3 | 8 | 72 |
| --- | --- | --- | --- | --- | --- | --- |
| Meaning | Target | A | Zero | B | Pulse 0 | Pulse 1 |

Leave all other sites zero. Set both pulse bits to 1 and the target to
0. If A and B are both zero, the site at position 4 on tick 4 reads 1,
and the site at position 36 on tick 36 reads 0. Setting either control
keeps both results at 0. The initial operands are visible again at
positions 32 through 35 on tick 32. The controls can be disturbed at
the instant a pulse reaches the target.

```python
from research.general.pulses.pulses import observe

assert observe((0, 0), 0, (1, 1), (4, 36)) == (1, 0)
assert observe((1, 0), 0, (1, 1), (4, 36)) == (0, 0)
```

The small example uses shorter return times found by exhaustive search.
The general proof uses a much larger bound so it can cover every size
without a search.

## Why the pulses work

Call the number of controls k. Let m be the number of additional bits
stored to the left of the target. Take L = max(0, 2k − 1). The following
conservative schedule works for every finite program.

```text
T[0]     = 2^(L + m)
T[n + 1] = T[n] + 2^(2*T[n] + m)
```

Place pulse n at site 2*T[n]. For a row x, read site j+t at tick t as
cell j of a moving register. In these coordinates, one Rule 30 step is

```text
next[j] = current[j] XOR (current[j+1] OR current[j+2]).
```

Three facts account for the result.

1. A blank right tail stays blank in this frame. Its rightmost possible
   bit is fixed. Moving one site to the left can at most double the
   return period, since that bit is XORed with a periodic signal. The
   first waiting time restores the whole original register.
2. A pulse at 2*T can first reach cell 0 at tick T. Its leading edge
   advances two sites per tick in the moving frame. A disagreement at
   the edge survives one step precisely when the intervening cell is
   zero. If all controls are zero, its path is initially clear. Otherwise
   the rightmost set control, at an odd site, blocks it. The target changes
   by XOR with the surviving pulse.
3. Include that pulse in the initial row and consider the next pulse.
   The new time gap is a return period for the entire old register.
   The long incoming path starts in blank space. Its last section sees
   exactly the same intervening cells as before, because the previous
   pulse was just outside those cells' light cones. Thus the same
   original controls gate every pulse.

At tick T[n], physical site T[n] therefore reads

```text
initial_target XOR (all_controls_zero AND (pulse[0] XOR ... XOR pulse[n])).
```

The m cells immediately to its left hold their original data. At tick
T[n] − T[0], the entire initial operand block is present again in the
moving frame. Changing the target cell alone at a checkpoint would
change the result at every later checkpoint.

## Running the 16-opcode computer after each pulse

Put the high register bit at site 0 and the other seven register sites
immediately to its left. Reserve enough space on the left for the input
cone of the compiled program. If the sequence takes t ticks, m = 7 + 2t
suffices. Every firing launches that same program with the newly gated
target as its second operand. After a prefix taking s ticks, its ordinary
result tap is at site T[n] − s on tick T[n] + s. All of this happens on
one orbit with zero tails.

The target persists, while the program and left register return to their
original values for the next launch. Program results do not automatically
feed back into the next pulse. The control test is fixed throughout and
the schedule grows as a tower of powers. This construction alone gives
neither general circuit routing nor a universal machine.

## Proofs

- [Pulse.lean](../../../Rule30/Pulse.lean) proves the single-edge test, timing,
  literal physical layout, `controlled`, `recall`, `preserved` and `live`.
- [PulseRegister.lean](../../../Rule30/PulseRegister.lean) proves that every prefix
  of the same instruction list runs after each pulse. Theorems `execute`
  and `result` cover the full eight-cell register and its output tap.
- [pulses.py](pulses.py) simulates actual Rule 30 steps and searches
  smaller common periods for demonstrations.

## Chaining different control tests

A second construction in [PulseChain.lean](../../../Rule30/PulseChain.lean)
lets the output of one stage become the incoming pulse of the next.
Each stage has its own raw target and its own block of fresh controls.
The stages execute from right to left. At the end of each stage, the
whole input cone for the next stage has been restored except for its
incoming bit, which is precisely the result just computed.

For example, place five independent bits A, B, C, D and E at initial
sites 0, 1, 4, 5 and 68. Leave all other sites zero.

| Tick | Site | Physical value |
| --- | --- | --- |
| 0 | 68 | E |
| 32 | 36 | R = C XOR (E AND NOT D) |
| 34 | 34 | A XOR (R AND NOT B) |

All 32 choices of these sites work. A list can have any finite length,
including stages with more than one control. The timing still grows
extremely quickly. This construction carries a single running bit.

It also implements all 16 binary operations on a fresh operand x and
the running bit b. For a truth table f, put f(x,0) at the stage target
and set its single control when f(x,0) and f(x,1) agree. Each of these
two sites depends only on x and that instruction. Every intermediate
result arrives on a single physical site by theorem `programmed`.

Run `python -m research pulse_chain` for a two-stage replay.
