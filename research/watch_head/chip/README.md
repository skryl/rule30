# One raw bit programs the next arrival

A five-cell Rule 30 pulse carries an accumulator through an arbitrary
sequence of Boolean instructions. Each instruction can apply any of
the 16 functions of the incoming bit Q and a fresh data bit D. Every
result takes the same physical form. A high result reaches the next
instruction in 668 ticks. A low result takes 683.

The programs can have any finite length. A single choice of periodic
exteriors works for every program, every data string and both initial
bits. An eight-cell observer on a fixed moving line reports exactly
when the final result is high. It needs no history or lookup table.
Its first report can be arbitrarily late. The parity example makes
every input bit essential.

The controller still has just one logical bit. The accumulated timing
difference is unbounded, but these gates do not yet read that difference
back into the controller. This is a one-pass machine. The proof gives
neither general writable memory nor Turing universality.

## An earlier computation supplies AND

```sh
make orbit_fast
python3 -m research watch_head_chip 11 --tables 68 --alarm
python3 -m research watch_head_chip 11 --tables 68 --toggle 1
python3 -m research watch_head_chip 10110 --alarm
python3 -m unittest discover -s tests -p 'test_watch_head_chip.py'
```

Each hex digit is a truth table, with output at bit Q+2D. Table 6
computes XOR and table 8 computes AND. The first command above starts
at zero. Rule 30 writes the result of XOR with one at physical site
−291 at tick 668. This single cell supplies the incoming one of the
next AND. Its result is one at site −585 at tick 1,336. The observer
first reports at tick 47,500.

The second command is a diagnostic copy. Flip just site −291 after
sampling tick 668. The AND now receives zero. It delivers zero at
site −570 at tick 1,351. The change in arrival time is part of the
autonomous dynamics following the diagnostic. The [substitution
theorem](../../../Rule30/WatchHeadChipValue.lean) proves this dependence for
both possible values, all instructions and arbitrary unused suffixes.
The normal machine has no edits.

The third command runs five XORs on one ordinary orbit. The data
below come from the independent native runner.

| Index | D | Incoming Q | Result | Tick | Result site |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 668 | −291 |
| 1 | 0 | 1 | 1 | 1,336 | −585 |
| 2 | 1 | 1 | 0 | 2,019 | −864 |
| 3 | 1 | 0 | 1 | 2,687 | −1,158 |
| 4 | 0 | 1 | 1 | 3,355 | −1,452 |

The first report is at tick 62,001. Changing any one of these
five inputs silences the observer forever. The parity theorem covers
every finite data string. The replay samples a finite time interval
and the infinite claim comes from Lean.

## Pulse and instruction format

Ray j is at physical site j+t at tick t. Rule 30 on these rays is

```text
H x(j) = x(j) XOR (x(j+1) OR x(j+2)).
```

At a transfer the five consecutive rays starting at j contain
`010Q1` in increasing site order. Higher rays are unrestricted.
The next gate occupies rays j−243 through j−1. Its low 157 cells
carry the opcode and its high 86 carry data. These separate fields
remain independent in all 15 waiting phases. At activation the
following four sites are one-hot and the data bit is at offset 161.
All offsets start at j−243.

| Opcode | Offset | Written bit |
|---|---:|---|
| hold | 109 | Q |
| invert | 106 | NOT Q |
| equal | 50 | Q XNOR D |
| both | 135 | Q AND D |

After exactly 170 ticks the new pulse starts at j−243. The old
payload cell does not have to be tracked. Only the new literal
at offset 3 of this new pulse varies.

Each instruction uses three gates, with data D, NOT D, NOT D.
The [compiler](../../../Rule30/WatchHeadChipProgram.lean) chooses the three
opcodes from the truth table alone. A final 233-cell timing card
regenerates the computed pulse, spending 158 ticks on high or 173 on
low. Every later instruction is initially present. Their waiting
phase returns to the required value at each arrival. The invariant
covers every unused cell at every intermediate tick.

Over n instructions with h high results the pulse consumes 962n
rays in 683n−15h ticks. At that time the result is literally at
physical site 683n−15h−962n+3. There is no external timer in this
transition. The [native replay](watch_head_chip.py) checks the
entire active field at every gate, the incoming marker, and the
first departure of each outgoing pair from its waiting phases.
A separate 64-instruction test reaches site −18,393 at tick 43,172.

## Why the alarm is exact

The right exterior is zero. The left exterior repeats 15 timing
cards, a period of 3,495 cells. The finite patch includes up to
14 extra timing cards so that the phase of the exterior is always
the same. Once the instructions end, the timing cards continue to
carry the last bit indefinitely.

At **every** tick t read eight sites in increasing order starting
at −260−⌊37t/79⌋. Look for `10110101`. This is a moving observation,
so no stationary or anywhere-in-space detection claim follows.

The [guard proof](../../../Rule30/WatchHeadChipGuard.lean) rules out the word
in the entire unread portion, including every joint. Compare the
pulse to the site four cells to the right of the observer's start.
At launch the pulse is 256 sites ahead of this reference in the
positive coordinate direction. Each ordinary gate increases this
gap by at least six. A high timing card reduces it by precisely one
and a low timing card increases it by at least 21. Thus the observer
stays strictly inside the fresh portion throughout every instruction.
It remains there forever for a low terminal bit.

With a high terminal bit, the gap eventually reaches zero at an
arrival. The high four bits of the fresh timing card followed by the
first four bits of `01011` then give the desired word. This gives a
provable positive witness time. The first report may occur earlier.
The observer itself has no time limit.

## Proof boundary

Import `Rule30.WatchHeadChipValue`. All names below are in
`Rule30.HeadChip`.

- `split`, `literal`, `idle` and `waitOne` identify the fields,
  literal controls and waiting orbit.
- `certified` and `crossing` use adaptive light cones. At each hop
  the kernel checks every completion of the unknown upper bits that
  could affect the retained region.
- `Live.fresh`, `Live.step`, `compiled`, `carry`, `visible` and
  `count` give the autonomous instruction invariant and timing law.
- `branch` proves the separate one-site diagnostic. `changed`
  propagates an arbitrary substituted bit through a parity suffix.
- `realization` proves the fixed exteriors. `correct`, `sensitive`
  and `unbounded` prove exact terminal reporting, sensitivity to each
  parity input and arbitrarily late first reports.
