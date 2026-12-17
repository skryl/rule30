# A changing command both causes and prevents a stationary alarm

One cell supplies both decisions on the unedited
[Quick register](../../quick/clock/README.md). Sometimes a new one at
site 5 produces a low alarm. Sometimes a new zero at the same site
prevents it. Both cases recur on every ready input. A fixed test
on fourteen other sites recognizes when the cell has this control.

| New command at site 5 | Gate at sites 0 through 2 | Register one tick later | Interval between instructions | Guaranteed wait for a changed command |
| --- | --- | --- | --- | --- |
| 0 | `001` | `11` | 8 ticks | At most 452 consecutive ticks |
| 1 | `000` | `00` | 16 ticks | At most 1,212 consecutive ticks |

These are upper bounds from **any** tick. Every low alarm from tick
15 onward comes from at least one of the rising edges in this table.
Some high gates are unrelated to a falling edge. The guarantee is
that genuinely decisive falling edges recur.

## What the orbit does

Each command is written by the ordinary Rule 30 update at site 5.
It takes the XOR of site 4 with the OR of sites 5 and 6 on the preceding
row. The fourteen-site test identifies a condition under which the
command can still take either value without affecting an intervening
high gate or its two register copies.

Measure time from the start of a round that contains an accepted
command. All sites below are ordinary, stationary positions.

* At one of ticks 1, 3, 4 or 5 the test accepts. Read the command at site 5.
* At tick 7 sites 0 through 2 read `001`. At tick 8 both register
  copies are one. Sites 3 through 5 read `001` exactly for command one.
* At tick 9 a NAND instruction starts. Its physical inputs at sites
  3 and 4 are both high exactly for command one.
* At tick 15 the gate reads `000` for command one and `001` for
  command zero. At tick 16 the register contains two copies of the
  complement of the command.
* The following instruction starts at tick 25 for command one or
  tick 17 for command zero.

Changing just the command cell on a separate copy switches these
two branches. This applies even if the command has stayed constant.
When it changed, this single substitution restores its immediately
preceding value. The whole comparison row evolves under Rule 30
thereafter. [Both copies](../../../Rule30/LampMissResult.lean) return
to the same family of clocks, with both recurrence guarantees intact.

## Read one row

The [enable test](../../../Rule30/LampMissSocket.lean) first reads the
three bits at sites −6, −5 and −4. The four patterns `001`, `010`,
`111` and `100` identify phases 1, 3, 4 and 5 respectively.
Any other pattern rejects. The remaining inputs are sites 1 through
4 and 6 through 12. This gives four tables on eleven bits, with
176, 172, 64 and 112 accepting entries respectively.

To construct an entry, take both possible values of site 5. Use the
known clock boundary to evaluate the local Rule 30 equations through
the high gate and the next tick. Require that both branches produce
the high gate and that the written operand is the supplied value
on each branch. This finite table is fixed once for all inputs.
No operation of the observer enters the automaton. The extra
comparison with the preceding row identifies which accepted inputs
are fresh changes. Neither the enable test nor the output alarm
needs that comparison.

## An empty input

The starting word 3 places two ones at sites 1 and 2, followed by
zeros. Each row below gives a real change at an accepted input.
The last column comes from a separate comparison with just the
old bit restored.

| Tick | Change | Gate tick | Gate | Next start | Next start after restoring the old bit |
| --- | --- | --- | --- | --- | --- |
| 9 | 0 to 1 | 23 | `000` | 33 | 25 |
| 37 | 1 to 0 | 47 | `001` | 49 | 57 |
| 53 | 0 to 1 | 63 | `000` | 73 | 65 |
| 67 | 0 to 1 | 79 | `000` | 89 | 81 |
| 93 | 1 to 0 | 103 | `001` | 105 | 113 |

The same gate can depend on more than one accepted input. For
instance the test also accepts at tick 11, when site 5 has stayed
high. Changing this later bit alone also reverses the gate at 23.

## Why both outcomes return

The [local check](../../../Rule30/LampMissBudget.lean) needs only
the first thirteen sites at a round boundary. Of 3,072 admissible
prefixes, 619 produce a low alarm on the next round, all with a
decisive rising edge. Another 660 have a decisive falling edge.

For falling edges the [certificate](../../../Rule30/LampMissRanks.lean)
contains eight binary trees with 13,064 leaves in total. At a round
boundary with no such edge the rank is odd, at least 3 and at most
111. Each successive quiet boundary has smaller rank. This leaves
room for at most 55 quiet rounds. The proof checks the local update
at every phase, allowing unrestricted bits beyond each prefix.
The rising-edge bound follows from the [low-transfer
bound](../lamp_nand/README.md) of 150 quiet rounds. Moving from round
boundaries to the actual write dates adds at most four ticks to
each window.

The result gives repeated physical control with no prepared list
of commands. It does not allow independent programming of the
successive commands. A low alarm is still compulsory, so the test
alone does not distinguish halting from nonhalting programs.

## Replay and verification

```sh
python -m research.general.lamp_miss.lamp_miss --all --exhaustive
python -m research.general.lamp_miss.miss_ranks --generate
python -m unittest tests.python.general.test_lamp_miss -v
lake build Rule30.LampMissResult
```
