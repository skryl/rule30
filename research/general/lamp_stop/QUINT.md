# Five physical states and every permutation

The register consists of 14 neighboring cells. Each action takes 30
Rule 30 ticks and leaves the next register 12 sites to the west. This
small machine can perform all 120 permutations of five states. Each
permutation has a program of exactly nine actions, padded with the
identity. Every program uses the same alternating left exterior and
blank right exterior.

| State | Cells from west to east | I | P | Q |
|---|---|---:|---:|---:|
| 0 | `01000110010111` | 0 | 3 | 0 |
| 1 | `01000110010010` | 1 | 0 | 1 |
| 2 | `01000110011011` | 2 | 4 | 3 |
| 3 | `01000110000010` | 3 | 1 | 4 |
| 4 | `01000110010001` | 4 | 2 | 2 |

Each column shows the next state. Read the program from left to right.
For example, starting in state 1, `IQP` leaves the register in state 1
twice before sending it to state 0. To reverse the order of all five
states, install `QQPQQPIII`. The three identity operations align its
output with every other compiled permutation.

```sh
python3 -m research.general.lamp_stop.quint --program IQP --state 1
python3 -m research.general.lamp_stop.quint --program IQP --state 1 --flip 60 -28
python3 -m research.general.lamp_stop.quint --permutation 4 3 2 1 0
python3 -m unittest tests.python.general.test_lamp_stop_quint
```

## A physical branch

Call the current east endpoint `j`. Site `j−2` is high only in state 0.
Site `j−3` is high only in state 2. States 1 and 3 differ at exactly
one site, `j−4`. Changing it selects the other state on the same
remaining program.

In the first two replays above, `j` starts at 0. At tick 60 it has
reached −24. Normally the high bit at −28 enters the last action in state
1. The result at tick 90 is a high at −38. The second replay toggles
only −28 after sampling tick 60. It enters that same action in state 3
and reaches state 1 with a low at −38. The intervention is a test of
causal dependence. The ordinary run requires no edits.

## Loading commands

Every action uses three ten-tick transitions. For each transition,
the eastern 14-cell word forces an effective boundary condition for
the next ten ticks. The installer works backward through that condition
to obtain the western data needed for the next word. Only the state-0
version of each action is needed to prepare the data. The compatibility
proof checks that all five incoming states require exactly this same
preparation and leave the rest of the program intact. The resulting
patch has 132 sites per action plus the 14 register sites. Data east
of the register can be arbitrary.

The next command is visible separately from the register. At each
action boundary exactly one of the following three cells is high.

| Command | Site |
|---|---:|
| I | j−23 |
| P | j−15 |
| Q | j−24 |

If a bit selects between different permutations, their nine-action
codes differ somewhere. At any such position the corresponding
one-hot site exposes the bit regardless of the earlier register or the
later program. Changing a selected permutation can change many cells
in the initial preparation. The single-cell experiment above concerns
the register, independently of this command encoding.

## What this establishes

A fixed-width branching program can use a fresh permutation selected
by a bit on each step. The same variable can occur repeatedly in its
input. A finite program of length `n` has a raw state-0 test after
`30n` ticks. Starting the east endpoint at `12n+2` puts that test at
site 0. Its time depends on program length. A [fixed detector](QUINT_BINARY.md#the-same-stationary-detector)
can instead report a selected final state at a single absolute
location, with silence at every other tick. The same construction
also supports [one-cell binary commands](QUINT_BINARY.md).

The [formula compiler](QUINT_FORMULA.md) installs two arbitrary
Boolean formulas in sequence. The first formula leaves a one-cell
branch. The second uses that bit to compute their conjunction. An
intervention on the branch changes the final alarm exactly when the
second formula is true. All future instructions are still prepared at
initialization in that construction. A [generated command](QUINT_WIRE.md)
can also control the next round indefinitely with one stored bit
and a periodic operand stream.

## Proofs and replay

- [Every permutation and fixed code length](../../../Rule30/LampStopQuintCode.lean)
- [One moving interface](../../../Rule30/LampStopQuint.lean)
- [Equality of the western preparations](../../../Rule30/LampStopQuintBridge.lean)
- [Physical transition words and all incoming cases](../../../Rule30/LampStopQuintCards.lean)
- [Every prefix of a program in one Rule 30 orbit](../../../Rule30/LampStopQuintRun.lean)
- [Common exteriors and single-cell steering](../../../Rule30/LampStopQuintPin.lean)
- [One-hot command sites](../../../Rule30/LampStopQuintChoice.lean)
- [A literal selector for any two distinct permutations](../../../Rule30/LampStopQuintSelector.lean)
- [Raw simulation and permutation compiler](quint.py)
