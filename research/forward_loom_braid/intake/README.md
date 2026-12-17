# A common stationary receiver for moving Braid programs

A moving nine-cell packet can feed the stationary Seam writer. For
a given finite continuation, exactly the same sites at and west of 0
work for all 16 gates and all operand pairs. Everything east of site 119
is arbitrary, even an infinite nonperiodic tail. This lets the packet
arrive after other gates have already run.

With no prior gates, the only installation west of the program is a
finite patch of length `2387 + 310 (|w| + 1)` followed by the usual
155-periodic wall. The other exterior can be blank. A single detector
asks whether site 0 ever has two consecutive lows, starting at tick 0.

## The transfer

At intake the two operands are at sites 119 and 111. The program occupies
sites 1 through 110. Numbering truth tables by the low-first bit at
`2a + b`, let `D = f(a,b)`. Every row of the following table is a
sample of the same evolving Rule 30 row.

| Tick | Sites | Observation |
| ---: | --- | --- |
| 0 | 89 through 119 | The live 22-cell opcode and nine-cell packet |
| 12 | 109 | The literal answer D. All other sites through 109 agree for all inputs and opcodes |
| 24, 36, 48, 60 | 99, 89, 79, 69 | D after each of four physical copy gates |
| 154 | 1 through 13 | A valid Seam writer state |
| 158 | 0, 1, 2 | Incoming command, zero and the complement of D |
| 159 | 1 | Incoming command XOR the complement of D |
| 174 and every 20 ticks thereafter | 0 through 3 | A successful occupied frame writes 0001 |

The stationary clock is high on all odd ticks up to the first missing
pulse. The first two consecutive lows start one tick before that pulse.
For `w` consisting of `2m` zeros followed by `n` ones, D = 1 gives the
first double low at `174 + 40m`. D = 0 gives high pulses forever and
`n + 1` writes, counting the implicit last occupied command. A diagnostic
flip of **only site 109 at tick 12** reverses the outcome. None of the
inputs, opcode, downstream commands or exterior cells change.

The longer transfer than [the 60-tick bridge](../bridge/README.md)
buys a common western rail and removes the blank-east requirement.
To check the hostile exterior, track how many eastern cells remain
known. A high last cell masks its unknown neighbor in Rule 30. A low
last cell costs one known cell. After 12 ticks at least 109 sites remain
known. Starting afresh from that prefix, at least 40 remain known after
142 more ticks. The writer needs 13. Each later observation has a finite
cone, so it agrees with a finite eastern completion inside the same
writer state. This proves the infinite quiet case as well.

## Where the alarm applies

The source comparison uses the marked cyclic tag program of
[Rejoin](../../forward_loom/rejoin/README.md). The 63-group reference prefix fixes the
starting phase and count. Here the moving program directly supplies the
phase. The proof compares the remaining contacts and writes with that
source and proves equivalence with issuing 11. It does not claim a
physical run of the 63 reference groups or an empty-queue detector.

An arbitrary earlier Braid program can feed this intake on one orbit.
The general proof uses the infinite inverse western controls for that
earlier program. For this composition the detector guarantee begins at
intake. Earlier pulses can fail. For example the two prior gates below
give a double low at tick 4 before intake at 24. The finite inverse in
the replay covers the requested observation cone. Extending the proof
to a quiet startup and fixed tails for arbitrary earlier programs
remains open. The transfer does not yet let arbitrary stored words
return on demand or establish universality.

## Reproduce

```sh
python -m research forward_loom_braid_intake 0000111 --right 101
python -m research forward_loom_braid_intake 0000111 --before 6 1 --before 8 0 --right 101
python -m unittest discover -s tests -p test_forward_loom_braid_intake.py
lake build Rule30.ForwardLoomBraidIntakeFinal
```

The first run uses NAND on 1 and 1. It writes four words in the quiet
branch. The diagnostic edit gives a first gap at 254 and misses the
pulse at 255. The raw replay samples all gates and writer contacts
before evaluating the reference tag source.

## Lean entry points

All declarations below are in `Rule30.ForwardLoom.Braid.Intake`.

- [Shield](../../../Rule30/ForwardLoomBraidShield.lean) proves the variable
  width bound for arbitrary eastern extensions.
- [Intake](../../../Rule30/ForwardLoomBraidIntake.lean) checks the program
  constants and two stages by kernel reduction.
- [Launch](../../../Rule30/ForwardLoomBraidLaunch.lean) proves installation,
  common first 109 cells except for D, and reentry after an edit.
- [Alarm](../../../Rule30/ForwardLoomBraidAlarm.lean) proves the one-site
  detector theorem `Prepared.alarm` and exact quiet and loud behavior.
- [Writes](../../../Rule30/ForwardLoomBraidWrites.lean) proves `Joined.visit`
  and `Joined.writes` at all reachable raw frames.
- [Feed](../../../Rule30/ForwardLoomBraidFeed.lean) proves `feed` for any
  earlier gate chain and `stream` for a protected Braid stream.
- [Copies](../../../Rule30/ForwardLoomBraidCopies.lean) verifies each complete
  31-cell gate, including the four transfers.
- [IntakeFinal](../../../Rule30/ForwardLoomBraidIntakeFinal.lean) proves the
  contrast `Prepared.both` and the unbounded family `Prepared.writes`.
