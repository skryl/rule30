# A stationary alarm for an arbitrary two-register program

Choose a finite list of two-bit updates. Each update can be **any
of the 256 maps** from a pair of bits to another pair. On one
ordinary Rule 30 orbit, each instruction reads the two cells written
by its predecessor. Both live values feed the final NOR gate.

Watch **site −3 for four consecutive readings 1001**, starting at
tick zero. The pattern occurs exactly when the final pair is 00.
Earlier pairs may equal 00 any number of times. No input bit, clock
phase or instruction count enters the detector.

This gives a four-state computation with an arbitrary number of
updates. The controller installs the instruction list and its
endpoint in advance. The station has two data bits. An unbounded
queue and an unknown first halt remain open.

## Run it

An instruction lists four digits in the order of inputs 00, 01, 10,
11. Digit 2 means output 10. For example 2130 implements
`(A,B) → (NOT B, A XOR B)`.

```sh
make orbit_fast preload_fast
python -m research watch_head_canal_twin_nor 00 2130 2130 2130
python -m research watch_head_canal_twin_nor 00 2130 2130 2130 --flip 2 a
python -m research watch_head_canal_twin_nor 00 2130 2130 2130 --flip 2 b
```

| Tick | Station origin | A | B |
| ---: | ---: | ---: | ---: |
| 0 | 20092 | 0 | 0 |
| 157 | 20017 | 1 | 0 |
| 314 | 19942 | 1 | 1 |
| 471 | 19867 | 0 | 0 |

The last step consumes the two **generated ones** at sites 19952
and 19948. A packet leaves site 19844 at tick 549. The first 01 at
sites 0 and 1 occurs at 62985. The first 1001 at −3 ends at 62993.
On separate diagnostic copies, flipping either generated one alone
prevents the alarm forever. The same is true of either bit at any
station of this run, including the final station.

For any sequence of permutations that ends at 00, changing a pair
to any different value at any one station prevents every alarm.
For general updates, replacing the pair at any station makes all
later stations and the stationary detector follow the substituted
computation. These interventions are tests. The ordinary program
requires no edits.

## Read an input word with a finite automaton

Assign a four-state transition map to each letter and choose a set
of accepting states. Compile one instruction per letter, followed
by a single instruction mapping the accepting states to 00 and
the others to 10. For example the following program counts ones
modulo four and accepts either odd residue.

```python
from research.watch_head_canal.twin_nor.watch_head_canal_twin_nor import automaton, replay

maps = {"0": "0123", "1": "1230"}
ops = automaton("10110", maps, {1, 3})
run = replay("00", ops)
print([r.pair for r in run.stations], run.alarm)
```

The compiler selects the maps from the letters and compiles the
control tape. It does not run the automaton to choose its output.
The preparation can mix command bits, so this is an encoding of
the word as a program. It makes no claim that one source letter
equals one initial Rule 30 cell.

## Layout and timing

Use [Twin](../../cyclic/scan_twin/README.md) with k instructions and extra
distance n ≥ 0. Set T = 157k, L = T + 13(n+1) and D = 41L.
The first station starts at D + 23 + 75k. The A and B cells are
10 and 6 sites east of each station origin. The controls depend
only on the instructions. Changing the initial pair changes only
its two physical cells. The left exterior has period 533 and the
right exterior can be blank. Arbitrary eastern continuations work.

Each instruction moves the origin 75 sites west in 157 ticks.
At tick T the last station lies at D+23. The field through D
is the phase-11 [Canal](../overview/README.md) background. The
next 22 cells contain `0x165716` and the following eleven hold
`401 + 1024A + 64B`, both low bit first.

* On 00, 78 ticks later a 16-bit `0x0ADB` packet appears at D.
  It travels 41 sites west every 129 ticks. The first vertical
  1001 ends at **20410k + 1763 + 1677n**.
* On 01, 10 or 11 a lock forms after 48 ticks. The rhythm at −3
  remains `1010110001101` forever, with no 1001.

Why is there no report during the program? A phase-11 half-line in
one row forces the same phase through a point 41 sites west in
the preceding row, regardless of the two unknown boundary bits.
Applying this fact backward proves the detector is protected at
every earlier tick. The detector itself always runs forward.

## Checks

```sh
python -m unittest discover -s tests -p test_watch_head_canal_twin_nor.py
python -m research watch_head_canal_twin_nor --lean | cmp - Rule30/WatchHeadCanalTwinNorTable.lean
lake build Rule30.WatchHeadCanalTwinNorDFA
```

In `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor`,
[Past](../../../Rule30/WatchHeadCanalTwinNorPast.lean) proves the backward
guarantee. [The panel](../../../Rule30/WatchHeadCanalTwinNor.lean) and
[Alarm](../../../Rule30/WatchHeadCanalTwinNorAlarm.lean) prove both outcomes.
[Program](../../../Rule30/WatchHeadCanalTwinNorProgram.lean) and
[Result](../../../Rule30/WatchHeadCanalTwinNorResult.lean) connect all
register updates, exteriors and the stationary report.
[Edit](../../../Rule30/WatchHeadCanalTwinNorEdit.lean) and
[Sensitive](../../../Rule30/WatchHeadCanalTwinNorSensitive.lean) prove
the substitution and permutation tests.
[DFA](../../../Rule30/WatchHeadCanalTwinNorDFA.lean) proves the automaton
correspondence at every input prefix.
