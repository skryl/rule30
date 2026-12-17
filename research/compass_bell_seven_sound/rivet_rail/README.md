# Eight ticks per register instruction

A list of two-bit instructions can drive the [stationary Pin
receiver](../rivet_pin/README.md). One physical
bit carries state through the entire list. At each instruction the
current data and two control cells are adjacent. The controls are
fresh at each step. The final register decides whether the clock
misses a high.

Here is the entire instruction set, in increasing site order.

| Controls | New value |
|---|---|
| 00 | old value |
| 10 | complement of old value |
| 01 | one |
| 11 | zero |

At position `m` put the fixed twelve bits of 3746, least significant
bit first, at `m−14..m−3`. The two controls `a,b` occupy `m−2,m−1`.
The register `r` occupies `m`. Every higher site is free.

* One tick later the cell at `m−1` holds `a XOR (b OR r)`.
* Seven ticks after the initial row, sites `m−7..m−5` read 10
  followed by the complement of that result.
* Eight ticks after the initial row the result is at `m−6`.
  Every cell below `m−6` is independent of **both controls,
  the register and all higher cells**. This is the key property
  for chaining the operations. [Rail.mask](../../../Rule30/CompassBellApertureSevenSoundPortRivetRail.lean)
  checks the four borderline sites, including all higher bits
  in their cones. Farther west ordinary locality suffices.

## Fitting the list

For length `L` and distance parameter `n`, let `s` be the
[Pin](../rivet_pin/README.md) input site for time
`8L`. Begin the register at `s+6L`. Instruction `j`, numbered
from zero, is read at `8j` with the register at `s+6(L−j)`.
The last register arrives at `s` at time `8L`. Its high value
causes the first **0010 at −3..0** at time
**6101 + 1040L + 1677n**. The first **00100 at −11** ends nineteen
ticks later. A low keeps the clock running and suppresses both
words forever. Both local sensors watch every tick.

The [installer](../../../Rule30/CompassBellApertureSevenSoundPortRivetRailLink.lean)
starts at the Pin panel and fits one western strip per instruction,
working backwards. Each inversion uses the fixed zero-control
boundary. It then inserts the two literal controls. The entire
initial row from the first register eastward is independent of
this construction. In particular either register value works on
the very same lower installation. At run time there is no steering.

[Rail.binary](../../../Rule30/CompassBellApertureSevenSoundPortRivetRailLogic.lean)
gives any binary Boolean operation applied successively to a list.
Encode each datum by the truth table for its action on the register.
For parity the instructions are just `(d,0)`. Every `d` is
essential to the final answer, regardless of all other data.

## Counterfactuals

The following are separate single-cell experiments on histories
which agree exactly with the original run through the preceding
tick.

* [Rail.operand](../../../Rule30/CompassBellApertureSevenSoundPortRivetRailControl.lean)
  flips either control at the moment of its use. The entire
  remaining computation uses the replacement instruction and
  all subsequent original instructions. [Rail.each](../../../Rule30/CompassBellApertureSevenSoundPortRivetRailLogic.lean)
  gives opposite alarms for every individual parity datum.
* `Rail.register` flips the live register at any instruction
  boundary, including the final submission.
* [Rail.incoming](../../../Rule30/CompassBellApertureSevenSoundPortRivetRailSignal.lean)
  flips the incoming complement at the seventh tick. It reverses
  the delivered value with all subsequent instructions intact.

These results concern finite preinstalled instruction lists.
The new running values are generated during the computation.
The instruction sequence and submission time are fixed at
installation. One register alone does not supply unbounded
working memory or a cyclic tag halting reduction.

## Raw replay

```sh
python -m research compass_bell_aperture_seven_sound_rivet_rail 10 10 00 10
python -m research compass_bell_aperture_seven_sound_rivet_rail 10 10 00 10 --edit 2 a
python -m research compass_bell_aperture_seven_sound_rivet_rail 10 10 00 10 --edit 2 in
python -m unittest discover -s tests -p '*_rivet_rail.py'
```

The ordinary register trace is 01001, with first alarms at 10261
and 10280. Either edit makes the run quiet. The replay reads the
operands, registers and intermediate transfers from the raw cone.
