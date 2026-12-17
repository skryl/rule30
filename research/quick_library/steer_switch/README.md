# Switch computes on the return journey

[Duet](../steer_duet/README.md) delivers two distinguishable
messages from a common location. Switch changes that message en route.
Each command takes 81 ordinary Rule 30 ticks and moves the current bit
30 cells west. All commands have the same timing on both inputs.
The stationary receiver can wait for the first reply without knowing
the program, its length, the input bit or the date.

## A physical register

At a command frame, let `j` be the head location. The register starts
at `j` and the raw cell at `j+1` is its value. The zero code is
`0x8` in four bits, the one code `0x306` in eleven bits. Both codes,
and all commands below, use low bits first in increasing site order.
The unused suffix to the east can be arbitrary.

| Command | Sites j−9 through j−3 | Output for input 0 | Output for input 1 |
|---|---:|---:|---:|
| clear | 0x30 | 0 | 0 |
| keep | 0x38 | 0 | 1 |
| toggle | 0x3e | 1 | 0 |
| set | 0x78 | 1 | 1 |
| erase | 0x7a | 0 | 0 |

The generated register is used by the next command. For any input bit
`s`, three pairs of commands admit a single additional input cell.

| Operation | Low logical input | High logical input | Physical pin for input d |
|---|---|---|---|
| s AND d | clear | keep | j−6 = d |
| s OR d | keep | set | j−3 = d |
| load d | erase | set | j−8 = 1−d |

The pin can be changed **at that frame** while preserving the history
up to that tick and every subsequent command. This is a counterfactual
test of dependence. The ordinary orbit has no edits. For example, after
any prefix, a load followed by any sequence of toggles and keeps returns
the load bit XOR the parity of the toggles. Changing the load pin reverses
the received symbol, no matter how long the later program is.

## Installation and proof

For a program of length `n`, put the first head at `J = 137 + 3562n`.
All sites at or west of zero have the same period-137 background on every
input. In the canonical installation sites above `J+10` are blank.
The command installer takes only the program. Both possible input codes
use exactly the same region west of the head.

Starting from the last instruction, pull each following deck back 81
ticks by solving the Rule 30 update for the left neighbor. Relative to
the current head this preload ends at or below `j−114`. The two rays
`j−113+t` and `j−112+t` agree with the intact background for every
`0 ≤ t < 81` on all ten branches. This lets Rule 30 evolve the preload
and the executing register side by side. At tick 81 the last preload
cell reaches `j−33`, the eastern end of the next command. The new
register starts three cells farther east.

* [Table](../../../Rule30/QuickLibrarySteerSwitchTable.lean),
  [Stage](../../../Rule30/QuickLibrarySteerSwitchStage.lean) and
  [Step](../../../Rule30/QuickLibrarySteerSwitchStep.lean) check finite cones
  with arbitrary eastern extensions.
* [Seam](../../../Rule30/QuickLibrarySteerSwitchSeam.lean) and
  [Deck](../../../Rule30/QuickLibrarySteerSwitchDeck.lean) verify the two rays,
  the inverse and the finite western guard.
* [Run](../../../Rule30/QuickLibrarySteerSwitchRun.lean) proves `Ready.next`
  and `Ready.generated` for every command prefix.
* [Receiver](../../../Rule30/QuickLibrarySteerSwitchReceiver.lean) proves
  `first` and `answer`. Before the last command finishes, distance
  alone protects the detector. Afterward Duet supplies the exact
  arrival at `81n + flight(result, J−30n)`. The first tick with unequal
  cells at −137 and 0 triggers a local lookup on −1 through 6.
* [Pin](../../../Rule30/QuickLibrarySteerSwitchPin.lean) proves `Ready.change`
  and `Ready.gate`. [Program](../../../Rule30/QuickLibrarySteerSwitchProgram.lean)
  proves the parity example and the end-to-end pin test `live`.

## Replay

```sh
make orbit_fast
python -m research quick_library_steer_switch
python -m research quick_library_steer_switch --flip 1
python -m research quick_library_steer_switch toggle keep set keep --flip 1 --pin and --prefix
python -m unittest discover -s tests -p test_quick_library_steer_switch.py
```

The default run executes keep, erase, toggle, keep. It returns one at
tick 60,552. The second run flips just the load pin of instruction 1,
at tick 81. It returns zero at tick 49,102. Both runs check every frame
and every tick through first contact. The optional `--prefix` checks
only the command frames.

The program is finite and consumed once. The receiver distinguishes the
first arriving symbol. Both alternatives arrive. Connecting these pins
to a recurring physical computation and obtaining a fixed halt alarm
for an unbounded tag run remain open.
