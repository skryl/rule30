# Autonomous writes to a moving register

The [one-bit register](REGISTER.md) now has a programmable sequence
of **hold, write zero, and write one** instructions. Set the three
inputs and the instructions at tick zero. Rule 30 executes the
writes on its own. Every program uses the same periodic western
background, the same zero eastern background and exactly the same
reading schedule.

## A short program

Use A = 1, B = 0, C = 1. Site zero computes A OR B at tick 155
and its AND with C at tick 375. Both answers are one. The register
starts with the complement of the second answer. The string
`1H0` requests a write of one, a hold, and a write of zero.

| Instruction just executed | Tick | Physical site | Bit |
| --- | --- | --- | --- |
| Initial computation | 1909 | −503 | 0 |
| Write one | 94261 | −32327 | 1 |
| Hold | 186613 | −64151 | 1 |
| Write zero | 278965 | −95975 | 0 |

Each reading samples one cell. The register moves 31,824 sites
west in 92,352 ticks per instruction. This is 52 periods of
the earlier register. After the last instruction the final
value persists forever, sampled every 1776 ticks, 612 sites
further west each time.

The [orbit proof](../../../Rule30/HiddenFollowPhaseScriptOrbit.lean)
works for any finite instruction list and any choice of a prefix
to execute. A [separate intervention theorem](../../../Rule30/HiddenFollowPhaseScriptControl.lean)
sets just one register cell at a chosen instruction boundary.
The rest of the program then runs exactly as if it had started
with that value. In particular a hold preserves a diagnostic
change and the next write overwrites it. The example above
requires no such intervention.

## Physical layout

Each opcode occupies 124,176 consecutive cells of the initial
row. Number instructions starting with zero. The first slot
lies immediately west of ray −2931. Each later slot lies
immediately west of its predecessor. The
[installation proof](../../../Rule30/HiddenFollowPhaseScriptInput.lean)
shows that cells outside these slots agree with the original
register. Within each slot the first command starts at clock
phase 16 + 26 i modulo 34, determined by the index i alone.
The [pin theorem](../../../Rule30/HiddenFollowPhaseScriptPins.lean)
recovers the opcode from two fixed cells 360 and 121,311 places
west of that slot boundary using known clock inversions.

To see how the three durations agree, count the smaller commands
between register samples. The [period-34 table](PHASE.md) gives
the costs of the original commands. A new [246-cell identity
section](../../../Rule30/HiddenFollowPhaseRest.lean) takes 180
ticks in any entering state. It preserves the state and advances
the western clock phase by 24.

| Opcode | Zero commands | One commands | Identity sections |
| --- | --- | --- | --- |
| Hold | 0 | 103 | 0 |
| Write either value | 62 | 7 | 255 |

Every slot also ends with the command one in which the next
register bit appears. The intervening commands occupy 122,982
cells in either case. A write begins with 56 zeros, then 255
identity sections, then five copies of `10`. To finish, `101`
sets the register to zero and `110` sets it to one. In both cases
the first zeros remove dependence on the preceding value.
The different durations of reaching the live cell in the final
command exactly compensate for the different arrival phases.
The [timing proof](../../../Rule30/HiddenFollowPhaseScriptSlot.lean)
checks all six combinations of opcode and old value.

## Scope and replay

This construction reuses one logical bit. An arbitrary finite
number of autonomous writes is possible by allocating one slot
per instruction in advance. The bit has yet to select its own
next opcode or address additional independent mutable registers.
The periodic continuation holds the final value. No fixed
halt alarm follows from that continuation alone.

Build the native orbit sampler for these long light cones.

```sh
make orbit_fast
python -m research.hidden_tile.follow.hidden_tile_follow_script 1 0 1 1H0
python -m research.hidden_tile.follow.hidden_tile_follow_script 1 0 1 1H0 --flip 1
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_script.py'
```

The diagnostic flips the cell immediately after the first write.
Its four readings are 0, 1, 0, 0. The [identity certificate
generator](hidden_tile_follow_rest.py) reproduces the
[Lean tables](../../../Rule30/HiddenFollowPhaseRestCheck.lean).

The [four-opcode construction](UNARY.md) adds inversion, yielding
running parity on smaller synchronized instruction slots.
