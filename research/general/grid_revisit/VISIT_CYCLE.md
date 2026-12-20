# A recurring physical carry with a local trigger

The [conditional carry](VISIT_DISPATCH.md) can run indefinitely on one
Rule 30 orbit. Each increment writes a high bit that the next two
operations read at the same moving ray. An ordinary 17-cell word marks
every operation. Lean proves the word occurs at exactly the intended
times, including during startup.

The initial row has a finite data patch, a blank western tail and a
fixed period-20 eastern tail. Only the input count a varies. The monitor
moves one site east per tick. This is a local instruction trigger.
A stationary halt signal and a program that decides which instruction
to execute next remain separate goals.

## Watch it run

From the repository root, build the packed runner and scan two full
periods. The second command below checks every tick for the literal
word. The argument is the last tick at which to look for a launch.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_visit_cycle --through 196607
python -m research.general.grid_revisit.grid_revisit_visit_cycle --pairs 2 --flip 0
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_visit_cycle.py'
python -m unittest discover -s tests/python/general -p 'test_orbit*.py'
```

For the default a = 255 the unedited orbit and a separate diagnostic
orbit give the following low two digits, in decimal.

| Launcher tick | Argument | Operation | Normal | One changed result |
|---|---|---|---|---|
| 214 | 1 | Hold | 0 → 0 | 0 → 0 |
| 25,450 | 0 | Increment | 0 → 1 | 0 → 1, then invert the high bit |
| 98,518 | 1 | Hold | 1 → 1 | 3 → 3 |
| 123,754 | 0 | Increment | 1 → 2 | 3 → 0 |

The diagnostic changes just the computed high output at tick 25,463.
The next high operand read occurs 73,066 ticks later. It also changes
the next increment, including when the low bit sends a carry. The
argument and the lower operand never change in this intervention. Both
readouts come from forward simulations. No external device copies the
output into a later input.

## Why it repeats

Number rays by `r = tick − physical site`. Place the western encoding
of a at rays 0 and above. Sites 1 through 292 hold the same plate as
the [finite two-count input](VISIT.md). At sites 293 and above, repeat
`11111000101110101000` in increasing site order. Each finite horizon
then agrees with a sufficiently long countdown board shifted so the
western operand begins at site 0. This proves the whole western strip
at tick `12j` is exactly the encoding of `a + j` for every j. The count
keeps growing without a width parameter.

A launch at tick t is the physical equality

```text
sites t−30 through t−14 = 11011010100111110
```

The word is the 17-bit representation of 0x1b53e. This equality holds
precisely when `t % 12 = 10` and the current count `A = a + floor(t/12)`
has one of two residues modulo 8192. Write `k = floor(A/8192)`.

| Residue | Cell at t−13 | Effect on the two low digits of k |
|---|---|---|
| 272 | 1 | Hold |
| 2375 | 0 | Add one modulo four |

The next hold is 6,089 twelve-tick pulses after the increment. Its
quotient is k + 1. At the increment's launch plus 13 ticks, ray 35 holds
bit 1 of k + 1. At the next hold's launch plus 11 ticks it holds that
same bit. Changing just this ray's value permanently complements all
its future values because Rule 30 XORs it with a function of strictly
earlier rays. At the next increment the new high operand XORs with the
current low operand to produce the next high output.

The absolute count A continues to advance every twelve ticks. The
generated arithmetic result is established on the low two digits of
the quotient. This does not yet implement an arbitrary unbounded write
to A. The displayed decimal values are explanations of the observed
bits. The 17-cell trigger and carry require no binary decoder.

## Checks

[The periodic limit](../../../Rule30/GridRevisitVisitDispatchStock.lean)
and [all-tick formula](../../../Rule30/GridRevisitVisitDispatchIdle.lean)
derive the orbit from the finite boards.
[The three relevant incoming profiles](../../../Rule30/GridRevisitVisitDispatchReturn.lean)
support the same launcher. [Cycle](../../../Rule30/GridRevisitVisitDispatchCycle.lean)
proves the marker, arithmetic and repetitions.
[Reuse](../../../Rule30/GridRevisitVisitDispatchReuse.lean) proves the two
later reads and the controlled next write after a real single-cell edit.

[Flag](../../../Rule30/GridRevisitVisitDispatchFlag.lean),
[FlagCheck](../../../Rule30/GridRevisitVisitDispatchFlagCheck.lean) and
[Signal](../../../Rule30/GridRevisitVisitDispatchSignal.lean) prove exact
recognition at every tick. The checked scan evaluates 512 packed lanes
for 768 ticks each. The four copies of each low 31-ray phase give an
exact 98,304-tick detection cycle.

The generic `rays(row, word, through, site=p)` helper reports all ticks
where word starts at site p + t. Its native `--rays word` mode takes a
binary cone of length `len(word)+2*through` in increasing site order.
The first output line names the backend. Each following line is a hit
time. Edits apply after inspection, including on a hit. The Python
fallback has the same semantics.
