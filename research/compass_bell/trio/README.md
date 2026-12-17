# Three ticks at one site read a Bell command

At an instruction starting at tick T, read **site T + 10** at
ticks T + 1, T + 2 and T + 3. The three bits distinguish every
combination of the current head and the marked instruction.

| Bits in time order | Head | Current instruction |
| --- | --- | --- |
| 000 | Empty | No command |
| 001 | Zero | Unmarked |
| 011 | One | Unmarked |
| 010 | Zero | Marked |
| 100 | One | Marked |

The first sample is the actual [Bell gate](../overview/README.md).
A one is a marked event. The other two updates supply enough
information to choose between popping a zero, executing the current
appendant and stopping on an empty tape. The table is the same for
every program, instruction index, terminal payload and input. Five
distinct statuses require at least three binary observations when
the decoder has no other information.

The site stays fixed over these three ticks. Its location changes
between commands. **The reader still has to find T.** A fourth
tick can reject one misleading phase of the clock, but even the
four-bit word occurs on an empty input that never visits the mark.

## A one written and read back

Take four entries, the first appending 1 and the others empty.
Mark the second entry. On tape 1 the first command writes a new
one. The second consumes that one. The next reading shows empty.

| First tick of reading | Fixed site for the reading | Three bits | Fourth bit |
| ---: | ---: | --- | --- |
| 1 | 10 | 011 | 0 |
| 1,671,969 | 1,671,978 | 100 | 1 |
| 1,678,113 | 1,678,122 | 000 | 0 |

The compact installation was replayed directly with AVX-512.
In the version with the whole program in the finite patch the marked
reading begins at tick 232,138,298,145. That date uses the verified
period reduction.

## Which other pulses survive?

One strobe takes 32 ordinary ticks. For a candidate at T = 32k,
let r be the master strobe index modulo 13, including the starting
phase of the input. The four samples on that column depend only on r.

~~~text
r     0    1    2    3    4    5    6    7    8    9   10   11   12
bits 0000 0110 1000 1001 0100 1100 1110 0010 0001 1101 0010 0011 1011
~~~

Only 2 and 3 give 100. Only 3 gives 1001. Every block of thirteen
consecutive strobes contains a 3. The same compact program on an
empty tape therefore shows 1000 at site 74 starting at tick 65 and
1001 at site 106 starting at tick 97. The latter is indistinguishable
by this local test from the genuine marked event in the table.

## Why it works

In coordinates moving one site right per tick, the fixed physical
column reads rays 9, 8, 7 and 6 in succession. On these rays the
upper [clock](../../watch_head/pilot/README.md) repeats every 26 ticks. The launch
index modulo 13 is determined by the head and mark. Lean computes
the short column for every residue and proves the correspondence
on the full trajectory.

The [two forward cursors](../duet/README.md) take their samples
after a delay of 20 ticks on even slots and 6 on odd slots. If a
physical reader arrives another h ticks late, it can wait the
original delay minus h modulo 26. All four readings still finish
within 32 ticks of arrival. Only the residue of h is needed. The
[synchronized receiver](../sync/README.md) can use the same
three-bit decoding with its own launch delay.

[Port and decoder](../../../Rule30/CompassBellTrioPort.lean) ·
[False alarms](../../../Rule30/CompassBellTrioPhase.lean) ·
[Delayed readings](../../../Rule30/CompassBellTrioDelay.lean) ·
[Simulation statements](../../../Rule30/CompassBellTrio.lean)

~~~sh
lake build Rule30.CompassBellTrio
make orbit_fast
python3 -m research compass_bell_trio --full
python3 -m research compass_bell_trio --packed
python3 -m unittest discover -s tests -p test_compass_bell_trio.py
~~~
