# A one-tick mark gate for any cyclic tag program

The original [Ring](../../compass/ring/README.md) had three program entries.
[Every three-entry marked source is decidable](../../compass/triad/README.md).
This version, called Bell, accepts **any number of entries, arbitrary
finite appendants, any designated phase and any finite binary input**.
The finite patch contains the program and tape. The same two periodic
backgrounds and the same observer work for every table.

At every genuine instruction start, two adjacent cells show the two
conditions for a marked event, both complemented. One Rule 30 update
computes their NOR. The output is one exactly when a one is about to
be consumed in the designated phase.

**The gate also fires between instructions.** Its full output repeats
[every 13 ticks](../../compass/seal_control/README.md). The observer chooses the
instants that count. It performs arithmetic on a distance that grows
without bound. The theorem establishes an exact signal at recognized
launches. A local test that works continuously remains open.

## The gate

Ray r at tick t means site t+r. At a launch ray 9 is high. Rays 10 and
11 carry the complements of the head-one signal and the nonempty
marked-phase signal. The next value of ray 9 is the XOR of one with
their OR. The gate has the same location relative to the right front
for every program and input.

| State | Clock residue | Rays 9, 10, 11 | Ray 9 one tick later |
| --- | ---: | --- | ---: |
| Empty | 0 | 111 | 0 |
| Other phase, head 0 | 10 | 111 | 0 |
| Other phase, head 1 | 1 | 101 | 0 |
| Designated phase, head 0 | 4 | 110 | 0 |
| Designated phase, head 1 | 3 | 100 | 1 |

Separate sites show emptiness (2), head zero (4), head one (15),
nonempty designated phase (29) and their marked result (24). These
signals are available at the launch itself. An empty appendant still
counts if its marked instruction consumes a one.

## A generated one fires the gate

Use the four rules `1`, empty, empty, empty. Mark phase 1, numbering
from zero. Start with tape `1`. The first instruction consumes that
one and **writes a new one**. Its first clearance leaves an empty
suffix at tick 800. At the next launch the written one is the head.
The second instruction is marked, despite having an empty appendant.

| Installation | First launch | Second launch | High output at physical site |
| --- | ---: | ---: | --- |
| Fixed table, compact tape | 0 | 1,671,968 | 1,671,978 at tick 1,671,969 |
| Program in the patch | 0 | 232,138,298,144 | 232,138,298,154 at tick 232,138,298,145 |

[The example proof](../../../Rule30/CompassBellExample.lean) checks both dates.
The first row also has a full native replay. For the second, the
replay uses the proved periods of the sampled strips. It does not
execute 232 billion ticks.

Now start the compact version with an **empty** tape. There is no
marked instruction. Nevertheless at tick 96 the three gate inputs
are 100 and site 106 is high at tick 97. In fact on every installed
run, each group of thirteen strobes contains a positive gate triple.
Every program and tape is installed at a phase of the same moving
trajectory. All of them have identical sets of freely located
[Cook words](../../general/cook/README.md).

## Why the encoding works

The seed is the [thirteen-phase clock](../../watch_head/pilot/README.md) with
zeros on the left and a period of 143 on the right. Strobe s denotes
the complete moving row after 32s+1 ticks of the seed. The right
tail is rotated back into alignment by adjusting the finite patch.
The program payload z serializes the dimensions, designated phase
and all entries. In the specialized fixed-table version the reader
already has the table and z is zero.

At instruction index j the clock is

```
s(j,w) = 64^j (B(j,w)+1)
B(j,[]) = 12 + 26z
B(j,b::w) = 63 − D + 64 B(j+1,w)
```

Here D is the sum of the current symbol's charge and a preview of the
next. On even slots the charges, in the four nonempty rows of the
table above, are 3, 25, 9, 23. On odd slots replace each charge c
by 26−c. The preview is zero for an empty suffix, otherwise thirteen
plus the next slot's charge.

Multiplication by 64 reverses sign modulo thirteen. The preview
therefore cancels the residue of the entire suffix, leaving s modulo
thirteen equal to the requested label. Every D is odd and between
1 and 63. Adding D times 64^j reaches the next multiple of 64^(j+1),
which is exactly the surviving word's launch. The first clearance of
the next six-bit block detects this event on the lower register.

Appending v at end address k raises the end body by
R = B(k,v) − (12 + 26z). On a fresh tape the shift is 64^k times R.
With a surviving prefix, the last digit must also acquire the preview
of v. The shift is 64^(k−1) times (64R minus that preview). The old
last bit cancels. Every other surviving digit is unchanged.

## How much work the observer does

The observer measures the distance from the leftmost one to ray −2.
This gives 64s at a launch. From its low power of two it obtains
the head address. Removing six-bit blocks until the residue indicates
empty gives both the end address and the stored program. A raw head
bit decides whether to use the selected entry. The observer waits
for the physical pop and calculates the extension time. At the
resulting launch the same procedure applies again.

The output decoder needs neither a previous row nor an absolute
origin. Locate the leftmost one and the rightmost site differing
from the site 143 places to its right. Subtract eight from their
separation. During the first 32 ticks of the instruction, including
the gate output tick, dividing this width by 64 and rounding down
recovers s. This yields the entire program, phase and tape.
The measurement is useful only given the timing premise.

## Proof and replay

* [Digit design](../../../Rule30/CompassBellCode.lean), [residue](../../../Rule30/CompassBellWord.lean) and [literal gate](../../../Rule30/CompassBellGate.lean)
* [First clearance](../../../Rule30/CompassBellPop.lean), [append](../../../Rule30/CompassBellGain.lean) and [word inversion](../../../Rule30/CompassBellDecode.lean)
* [Observer](../../../Rule30/CompassBellEvent.lean), [simulation invariant](../../../Rule30/CompassBellState.lean) and [program format](../../../Rule30/CompassBellProgram.lean)
* [All launches](../../../Rule30/CompassBellOrbit.lean), [output](../../../Rule30/CompassBellOutput.lean) and [false positives](../../../Rule30/CompassBellSignal.lean)

```sh
make orbit_fast
python3 -m research compass_bell --full
python3 -m research compass_bell --packed
python3 -m research compass_bell --packed --rules '01,,,1000' --mark 2
python3 -m unittest discover -s tests -p test_compass_bell.py
lake build Rule30.CompassBellExample
```

The complete patch can be exponentially large. Use full replay for
small examples. The default replay reduces the lower probe by its
band period and the upper probes by their 26-tick period, then
checks the cells using an independent Rule 30 runner.
