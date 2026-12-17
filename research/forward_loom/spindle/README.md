# Spindle holds three independent records and detects Bobbin NAND

Three input cells at **36, 30, 31** select the initial bits a, b, c.
All other sites are identical across all eight choices for a fixed
program. After 61,500 ordinary Rule 30 ticks the bits occupy the
stationary sites **4, 6, 7**. The same sites return every T = 86,009
ticks. Two or three payloads can circulate and generate daughters
indefinitely. A second program computes NAND by detecting exhaustion
of the [Bobbin](../../forward_loom_bobbin/overview/README.md) cyclic tag system.

## Raw data and common control

The 12 sites starting at 30 have little-endian value
2876 + 64a + b + 2c. Five copies of the 19-bit spin 327684 carry the
input to a [Holly Nine](../../hidden_tile/holly_nine_return/README.md) station at
tick 65. Five stationary visits with opcodes 4 1 8 23 20 finish
loading. The instruction stream thereafter gives the seven visits in
each row of the table, each lasting 12,287 ticks.

| Instruction | Opcodes | New slots |
| --- | --- | --- |
| keep | 1 8 20 8 2 23 25 | a, b, c |
| pair | 1 1 4 4 4 0 20 | b, ¬a, c |
| trio | 1 0 4 25 4 2 3 | b, c, ¬a |
| rotate | 2 6 0 4 8 6 2 | b, c, a |
| mix | 0 1 25 1 3 4 4 | b, c, a XOR b |
| toggle | 1 0 0 2 3 1 2 | a, b, c XOR (a AND b) |
| sense | 5 2 8 8 2 6 2 | a, b, c |
| NAND continuation | 5 20 11 2 26 16 2 | residual queue below |

The eight stationary codes in binary input order are Holly phases
3, 0, 4, 7, 2, 8, 1, 5. The slots are directly readable individual
bits in those codes. Other check cells can depend on the payload
after loading. Opcodes 16, 20, 23 and 25 come from Bobbin and
[Retry](../retry/README.md). Opcode 11 takes the ordinary landing
and then Holly operations 2 0 0. Opcode 26 takes operations 0 2 and
the alternate landing.

`Pins.independent` and `Pins.Ready.arrival` prove independent inputs
and the raw transition, with an unrestricted suffix from site 42.
`Pins.Ready.periodic` supplies an eventually periodic western exterior
for every eventually repeating stream. The canonical eastern exterior
is zero. The western control depends only on the program and is
installed once. All updates thereafter are Rule 30.

`At.intrinsic` certifies a nondestructive test for exactly 010 when
sense is selected. Other storage and update instructions are quiet.
For example, trio followed by toggle changes the freshly generated
third bit to (¬a) XOR (b AND c) while preserving b and c. These are
programmable register operations. Their use alone gives no claim
about a tag computation.

## Exact FIFO

Bobbin appends 10000, 00100, 01000, 0, 00110 in successive phases on
a one and nothing on a zero. Use P = 10000, X = 01000 for false and
Y = 00100 for true. Consuming five commands on an aligned record
appends P for P, Y for X and X for Y.

Put d copies of P after **each** of the two or three payloads, for
any d ≥ 0. A single repeated control applies pair or trio followed
by d copies of keep. No bit controls the clock. `At.tape` decodes
the complete literal cyclic tag tape after every five commands from
the slots and position in this repeating schedule. `At.tail` reads
the latest daughter from site 6 or 7, throughout the intervening
padding. `At.onePass` and `At.twoPasses` give all complements after
one sweep and the original bits after two, starting at any payload
return. The FIFO never empties. Neither detector fires at any time.

One causal check uses the initial trio 100, d = 0. At block 6r + 1
the generated tail and the two waiting older records are 000.
Changing just site 7 to one at this return leaves both older payloads
intact. The next three slot triples change from 001, 011, 111 to
011, 111, 110. Thus the edited daughter becomes the head and changes
its own eventual daughter. `edit` proves the entire future. This
single intervention is separate from the autonomous FIFO.

## Two-input NAND by actual exhaustion

Use c = 1 for the pending mode and interpret a,b as the initial tape
bit(a) bit(b) 0 with bit(0) = X and bit(1) = Y. Two ordinary pair
instructions produce (b, ¬a, 1), then (¬a, ¬b, 1). The generated
records appearing at sites 4 and 6 are exactly the payloads in the
remaining tape 0 bit(¬a) bit(¬b). From then on repeat just the NAND
continuation forever. The eight reachable residual tapes and their
codes implement the same five-command update on each visit.

| Phase | Tape | Next phase |
| --- | --- | --- |
| 0 | Y Y 0 | 0 |
| 1 | 00010 00 | 3 |
| 3 | 000 | 4 |
| 4 | empty | 4 |
| 5 | 00010 0 Y | 1 |
| 6 | Y 00 | 1 |
| 7 | Y 0 Y | 8 |
| 8 | 00010 0 X | 6 |

`Nand.Loaded.words` reads the first two daughters. `Nand.Loaded.tape`
recovers the full subsequent queue. `Nand.Loaded.signal` identifies
**0110 at sites 4 through 7** exactly on empty block returns in this
program. The same four bits can occur in other contexts, including a
live 010 trio. The physical receiver distinguishes these contexts.

At every ordinary tick the 4,580-cell spatial marker starting at
−4964 and the 4,096-tick vertical pattern starting at site −869 are
both equivalent to

    t = 61,500 + T k + 952 for some k with the tape after 5k commands empty.

The vertical pattern is dated by its first sample. The 11 reference
has period T at the sensor from block two. Once the NAND program
starts, `Nand.Loaded.loss` identifies exactly the missing highs
relative to this reference, 486 ticks after each alarm. The alarm
itself needs no reference trajectory or external clock.

| Inputs | First empty command | First empty block | First alarm tick |
| --- | --- | --- | --- |
| 00 | 23 | 5 | 492,497 |
| 01 | 28 | 6 | 578,506 |
| 10 | 33 | 7 | 664,515 |
| 11 | never | never | never |

The three positive cases signal again every T ticks. No detector can
fire early, including during raw loading. The 11 tape repeats after
five tag commands and both detectors stay silent forever. As a
diagnostic, for any positive input raise just site 7 when the final
000 remainder appears. The machine enters the permanent 11 loop.
`Nand.Loaded.veto` rules out both alarms thereafter and even across
that edit. The unmodified construction has no such interventions.

## Feeding the registers into NAND

`Buffer.row d r a b` first performs r payload transfers with gap d
and then sends the actual resulting slots straight into NAND. For
m = (d+1)r, replace the 61,500 offset above by 61,500 + T m, and
use the two payloads then present as the NAND inputs. The consumer
start is scheduled independently of all data. There is no new row
installation. `Buffer.alarm` covers every tick from the original
input. `Buffer.independent` and `Buffer.periodic` fix all other
sites and the common western exterior across all four pairs.

The padded FIFO and the NAND tape have distinct source meanings.
The latter includes a trailing zero represented by the pending mode.
This composition passes the stored bits into that encoding. It does
not assert that the FIFO itself generated an extra terminal zero.
Padding allows unbounded delay while the independent payload count
remains bounded by three. The residual table covers a restricted
family of queues. General cyclic tag simulation and universality
remain open.

## Reproduction

```sh
python -m unittest discover -s tests -p test_forward_loom_spindle.py
python -m research forward_loom_spindle pair 01 --gap 3 --blocks 16
python -m research forward_loom_spindle trio 100 --blocks 4 --edit 1 --raw
python -m research forward_loom_spindle nand 00 --raw
python -m research forward_loom_spindle nand 10 --edit 6 --raw
python -m research forward_loom_spindle nand 11 --raw
python -m research forward_loom_spindle nand 01 --gap 2 --transfers 3 --blocks 17
```

The raw check runs a finite light cone. It compares each protected
register return, the full spatial word at each candidate visit and
the full vertical pattern at each candidate block. The all-time
claims, including starts between samples, are proved in Lean.
Import `Rule30.ForwardLoomSpindleVeto` for the complete development.
