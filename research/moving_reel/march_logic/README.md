# Programmable operations on a travelling register

[March](../march/README.md) hands one bit 13 sites west every 26
ticks. The four possible updates of one bit now work at every handoff.
The program can be any finite list. It can also repeat forever.

```text
Command          N   I   N   1   I   N   0   I
Register       0 → 1 → 1 → 0 → 1 → 1 → 0 → 0 → 0
```

All the arrows occur on one ordinary Rule 30 orbit. The input bit is
at site 3. After k commands, site `3−13k` at tick `26k` holds the
updated bit. No further writes are required.

## The handoff

Take the current station as origin. The bit at site 3 drives the
result at −10. The command is physically present as a 13-cell arm
at −13 through −1 and a 26-tick trace at −14. A neighboring trace
at −13 is constrained only when site −14 is low. The following
values pack the earliest tick or westernmost cell into the low bit.

| Command | Result | Arm | Site −14 | Constrained trace |
| --- | --- | --- | --- | --- |
| I | Keep | `87` | `3563e54` | `800023` |
| N | Invert | `87` | `3573e54` | `800023` |
| 0 | Clear | `86` | `3563e74` | `898002` |
| 1 | Set | `8f` | `3d63e54` | `90123` |

For I and N the arm and the constrained trace are identical. The
only difference on the driving pin is one bit at tick 16. The new
register is the XOR of that physical bit and the incoming register.
This allows an arbitrary running parity calculation.

[Logic.execute](../../../Rule30/MovingReelMarchProgram.lean) proves the token
value and the entire western encoding of the remaining program at
every step. The [local proof](../../../Rule30/MovingReelMarchLogic.lean)
allows either eastern extension on every tick. The new seven-bit
word is `0x4a` for high and `0x52` for low. The alternate high
`0x5a` allows a single-site input choice. In a separate diagnostic
at **any** low handoff, raising just site 3 changes the incoming
value used by the gate. The command stays the same. A copy or invert
changes its output and a set or clear overwrites the change.

## Installation and scope

For every finite list of n commands the installer changes only
sites `[−845n,6]` between a fixed period-143 western background and
a blank east. The [decoder](../../../Rule30/MovingReelMarchDecode.lean) reads
the command or the end of the list from a bounded neighborhood.
It proves the finite program and initial bit are jointly recoverable.
Execution never consults this decoder.

For an eventually periodic infinite instruction stream,
[Logic.periodic](../../../Rule30/MovingReelMarchExterior.lean) proves
eventual spatial periodicity of the initial western tape. In this
version the exterior depends on the instruction stream. Both bit
values share it. The [column recursion](../../../Rule30/MovingReelMarchTape.lean)
computes each cell from finitely many commands. The program
installer does not evaluate the register.

The data register is live and reusable. The commands are prescribed
in advance. A growing data store and a rule for the generated data
to select future operations remain open. The moving end-of-list
decoder does not supply a stationary halt detector.

## Checks

```sh
lake build Rule30.MovingReelMarchDecode
python3 -m research moving_reel_march_logic NIN1IN0I --full
python3 -m research moving_reel_march_logic NIN1IN0I --edit 0
python3 -m research moving_reel_march_logic NIN1IN0I --turns 256
python3 -m unittest discover -s tests -p test_moving_reel_march_logic.py
```

With `--turns`, the word repeats indefinitely. The argument selects
the finite replay horizon on that same orbit.
