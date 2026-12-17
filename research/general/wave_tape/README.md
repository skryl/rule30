# A stored selector chooses the time of the next write

A Rule 30 receiver reads two control bits U and V. The first affects
a preloaded pair by tick 15. The second can change the same destination
at tick 23, while leaving the entire first packet unchanged. **The new
high value at tick 23 controls another pair.** A stored bit chooses
whether this value changes the early write or the late write at that
second destination. The same fixed gate handles all choices of data.

## A two-round experiment

Start with U = V = 1. Set the first destination to A1 and the second
to 01. Compare the ordinary orbit with a copy in which just the cell
at tick 23 and site −7 is flipped. The comparison uses the same seed
and the same evolution before and after that one edit.

| A | Observation | Ordinary pair | After the flip |
| --- | --- | --- | --- |
| 0 | First destination at tick 15 | 10 | 10 |
| 0 | First destination at tick 23 | 11 | 10 |
| 0 | Second destination at tick 50 | 01 | 01 |
| 0 | Second destination at tick 65 | 11 | 10 |
| 0 | Second destination at tick 73 | 01 | 11 |
| 1 | First destination at tick 15 | 00 | 00 |
| 1 | First destination at tick 23 | 01 | 00 |
| 1 | Second destination at tick 50 | 01 | 01 |
| 1 | Second destination at tick 65 | 10 | 10 |
| 1 | Second destination at tick 73 | 10 | 11 |

For A = 0 the **high** bit at tick 65 changes. Its value at tick 73
is the same in both experiments, although the low bit then records
the earlier difference. For A = 1 only the late high bit changes.
The theorem `selected` checks both cases, both values of V, every
second preload, and the full unread half-line.

```sh
python3 -m research wave_tape 11 01 01
python3 -m research wave_tape 11 01 01 --flips 00001
python3 -m research wave_tape 11 11 01
python3 -m research wave_tape 11 11 01 --flips 00001
python3 -m research wave_tape 11 11 01 --flips 00100
python3 -m unittest discover -s tests -p test_wave_tape.py
```

The last replay instead flips the control cell three ticks after the
first write. For U = 1 it always changes the second high result. In
the display the flags and the fields are ordered by time. The five
flags refer to the two data bits at tick 15, the control at tick 18,
and the two data bits at tick 23. The display shows the edited
values when a diagnostic is used. The control column is marked
`-` for U = 0, where no control intervention is specified.

## The actual cells

In a packet `U111V1`, the data are the first and fifth cells in
increasing site order. A ray is the physical site minus the tick.
Let the preload be `(A,B)` and define

```text
L = NOT A
D = B XOR U
C = L XOR D
E = D XOR (U AND V)
```

| Local tick | Physical sites | Rays | Reading |
| ---: | --- | --- | --- |
| 0 | 0, 4 | 0, 4 | Incoming U,V |
| 0 | −34, −30 | −34, −30 | Preload A,B |
| 15 | −19, −15 | −34, −30 | First write L,D |
| 18 | −4 | −22 | Control V if U is 1 |
| 23 | −11, −7 | −34, −30 | Second write C,E |
| 50 | −30, −26 | −80, −76 | Next incoming pair |

Round k starts 30k sites to the left and 50k ticks later. Its third
and fifth readings are on the same destination rays. The output is
computed by the following fixed function of the *actual* readings,
including when one or both writes are edited.

| Condition | Next pair |
| --- | --- |
| D = 1 | `(L,NOT L)` |
| D = 0 and L = 1 | `(NAND(C,E),1)` |
| D = 0 and L = 0 | `(1,C OR NOT E)` |

Every combination of the four data flips is covered. When U = 1
the middle control can also be flipped independently. In each case
the full program strictly to the left of the new sender equals the
compiled program for the rest of the list. This is why a diagnostic
can be followed indefinitely far through any supplied continuation.

## Independently programmable records

The three live sender states are 10, 01 and 11. A load of 01 cycles
10 → 11 → 01 → 10. A load of 11 swaps 10 and 11 and fixes 01.
Any sequence of these instructions keeps two distinct states
distinct. The two readings of the high bit together identify the
incoming live state when the preload is known.

A record `(a,b)` occupies seven successive pairs with high bit 1.
Their low bits are `a, NOT a, a, a, b, 0, 1`. At each record start the
incoming pair is `(1,v)`. The first two addresses implement the
selected early or late write. The remaining five return the sender
to `(1,v XOR b)`. The record depends only on a and b. Starting it with
a different v requires one change at site 4 of the original seed.
Changing the first record's late result in a diagnostic copy reverses
the running bit for every later record.

```sh
python3 -m research wave_tape 10 01 11 00 --records
python3 -m research wave_tape 10 01 11 00 --records --flips 00001
```

The initial program for a finite word uses the same period-14 left
background `0x2197` in the same phase, and zeros to the right of site
5. The possible patch for n raw destination pairs is confined to
sites −294n through 5. Only the needed smaller window is simulated.
Each program is compiled by inverting the commands once, then the
replay updates a single packed row.

## Common rows and a growing array

A separate timing theorem inserts earlier copies of the three-cycle
to make the observations simultaneous. From slot s the next address
is at `s + 2^(6+80*(s+1))`. This is a multiple of the earlier strip's
clock in rounds and the number of intervening commands is divisible
by three. Every earlier address is therefore at the desired phase
when the latest address is reached. The first gap is already `2^86`
rounds. The Python replay uses adjacent rounds.

At the common first-write row any sequence of packets `(L,D)` and
any independent control bits V are attainable. Three intervening
permutations per entry suffice to arrange the senders. Eight ticks
later each packet has become `(L XOR D,D XOR V)`. The theorem
`concurrent` permits simultaneous edits to the first data row, the
control cells three ticks later, and the second data row five ticks
after that. It predicts the later output pair at each address.
These edits test local causal dependence and are unnecessary for
ordinary evolution.

A second construction repeats the 11 instruction forever. It uses a
different fixed left field, proven eventually periodic with no claim
of period 14. Its incoming bit alternates. At the sparse common rows
the number of visible packets grows without bound. Every first
packet reads 00 and every second packet reads `(0,v)`. A single flip
of the high result at tick 23 reverses every sampled high bit from
then on, including at all newly reached addresses.

```sh
python3 -m research wave_tape 11 --stream 8
python3 -m research wave_tape 11 --stream 8 --flips 00001
```

The ordinary stream repeats one instruction with a two-state signal.
Its growing array holds copies of the same bit. Arbitrary independent
preloads and controls still require a finite initialized program.

## Proof index

Each module is under `Rule30.Crossing`. The namespace is
`Rule30.PhaseReader.Memory.Route.Waves`.

| Module | Main results |
| --- | --- |
| `SecondSignal` | `arrived`, `Mark.next` give the two writes and exact guards |
| `SecondControl` | `both`, `restored` certify dispatch and program restoration |
| `SecondTape` | `phase`, `fixed_tails` prove the common left phase and patch bound |
| `SecondPass` | `Ready.diagnostic`, `reached`, `physical` verify an arbitrary word |
| `SecondRoute` | `actual`, `selected`, `sustained` prove the timing choice and continued effect |
| `SecondSpacing` | `filled`, `timing` establish the sparse simultaneous clock |
| `SecondImage` | `synchronized`, `arbitrary` align arbitrary data and controls |
| `SecondPulse` | `control`, `pulse_pass` isolate the control at tick 18 |
| `SecondArray` | `concurrent` verifies simultaneous diagnostic masks |
| `SecondWord` | `entered`, `continued`, `source_bit`, `fanout` prove record operation |
| `SecondGrowth` | `Stream.fixed`, `Stream.growing`, `Stream.propagates` prove the infinite copy experiment |
