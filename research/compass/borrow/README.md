# A recurring zero test controls a signed counter

Every 64 ticks Rule 30 tests whether a two-bit register A is zero.
A single cell holds the result while the old parity of a second
register B is still available. The next tick uses that flag to write
B's new parity. Both scratches clear, and the next operation reads
the updated registers. B can be any signed integer.

```text
flag = [A = 0]
A'   = A − 1 modulo 4
B'   = B − flag
```

The [wide subtractor](../../forward/borrow/README.md) tests a word of arbitrary
length but replays its inputs on successive sweeps. Here both updated
values feed the next instruction, with the restriction that **the
tested word has two bits**. The pair represents a single countdown
`4B + A`. The flag recurs once every four commands, independently
of B. A test of all of B that could change the instruction remains
open.

## A short run

```sh
python3 -m research compass_borrow 2 2 --rounds 12 --search
```

| Launch tick | A | B | Flag 47 ticks later | Updated B |
|---:|---:|---:|---:|---:|
| 0 | 2 | 2 | 0 | 2 |
| 64 | 1 | 2 | 0 | 2 |
| 128 | 0 | 2 | 1 | 1 |
| 192 | 3 | 1 | 0 | 1 |
| 256 | 2 | 1 | 0 | 1 |
| 320 | 1 | 1 | 0 | 1 |
| 384 | 0 | 1 | 1 | 0 |
| 448 | 3 | 0 | 0 | 0 |
| 512 | 2 | 0 | 0 | 0 |
| 576 | 1 | 0 | 0 | 0 |
| 640 | 0 | 0 | 1 | −1 |

At tick 640 the stationary sites 0 through 8 display `111001010`.
The same nine-site test is enabled at every physical tick on every
input. It reports exactly the joint zero. It does not drive the flag.
The computation continues after a report.

## The flag and the write

A ray holds a raw cell moving one site right per tick. Measure
addresses relative to the moving origin, which starts at
`−64(4B + A)` in the initial encoding. A word `0x4b1c601` occupies
rays 27 through 53 with its low bit at 27. Higher rays are blank.
At a launch, C and D are A's two bits, low first, P is B's parity
and W and E are scratch cells.

| Delay | Ray 26 | Ray 25 | Ray 24 | Ray 23 | Ray 22 |
|---:|---|---|---|---|---|
| 0 | C | D | 0 | 0 | P |
| 47 | | | [A = 0] | 0 | P |
| 48 | | | | | P XOR [A = 0] |
| 64 | ¬C | D XOR ¬C | 0 | 0 | P XOR [A = 0] |
| 111 | | | [A′ = 0] | 0 | P XOR [A = 0] |

Omitted entries are unconstrained by the table. At tick 47 the
inputs of the next update are literally P, 0 and W in increasing
site order. The Rule 30 formula `P XOR (0 OR W)` writes the new
parity. The program above C is restored at tick 64.

B's next bit Q is the complement of the cell on ray 21 at offset
23. At offset 87 the complement of that same ray is
`Q XOR (W AND NOT P)`. Thus the first two bits of B can be read
without a table. The [physical gate proof](../../../Rule30/CompassBorrowGate.lean)
applies to arbitrary contents below ray 22, including either value
at ray 21, even before imposing the full signed encoding.

Two [one-cell tests](../../../Rule30/CompassBorrowTest.lean) isolate the
dependencies.

* Complement only the completed flag W at tick 47. This reverses
  the writes at ray 22 at offsets 48 and 64, with both new A bits
  unchanged at offset 64. No subsequent reset of W is assumed in
  this diagnostic.
* Starting again from the ordinary orbit, complement only the newly
  written parity at tick 48. This reverses the next Q reading at
  offset 87. The parity is opposite at every later launch and every
  later parity write. The A bits and all later zero flags are identical
  to those of the ordinary run.

The ordinary orbit runs from the initial patch without either edit.
[operation, command and tests](../../../Rule30/CompassBorrowUse.lean) apply
after any number of cycles.

## The whole word and the detector

Both inputs are independent. Use two low-first bits of A, followed by
a sign bit and the low-first binary magnitude of B. The [encoder](../../../Rule30/CompassBorrowEncoding.lean)
uses the period-155 left background of the [signed register](../four_signed/README.md)
and a blank right background for every input.

Write `z = −4B − A`. At z equal to zero the raw word on sites 0
through 53 is `0x258e30080000a7`, low bit first. For nonnegative z,
advance this seed by `64z` ticks. For negative z, invert the required
window of the seed against the blank right side and position it at
the earlier origin. The physical patch ends at `53 + 64z`. Its
first site is `−93z` when z is nonnegative and `992z` otherwise.
The inverse is part of the input preparation.

[Pages](../../../Rule30/CompassBorrowPages.lean) proves the bounds on the
periodic tails. [The state law](../../../Rule30/CompassBorrowState.lean) gives
a rank increase of exactly one, and [the simulation](../../../Rule30/CompassBorrowCounter.lean)
identifies the whole row after every command with the encoding of
the new state. Each four commands subtract exactly one from B.

For the detector, the stationary ten-tick engine excludes the marker
at every positive time from the seed. In the past the blank right
side rules it out except within 53 ticks of the seed. The kernel
checks those remaining times. [exact_signal](../../../Rule30/CompassBorrowAlarm.lean)
therefore proves a hit at elapsed tick t precisely when `64z + t = 0`.
In particular a negative initial B can never report.

## Higher digits

Changing B by `2^i` at fixed A changes a first ray `r(i)` and leaves
all rays above it identical in coordinates relative to the launch
origin. The [carry proof](../../../Rule30/CompassBorrowCarry.lean) obtains these
positions from the seed after `4 · 2^i` commands. The rays decrease
strictly, starting at 22, 21, 19, 15 and 13. The search distance from
ray 22 is at most `30 + 157 · 4 · 2^i`.

The measured bit on this ray changes polarity when adding `2^i`
and repeats when adding `2^(i+1)`. Compare it to the expected bit
for the current A and the already recovered low digits of B. A
mismatch sets the next bit. Any fixed delay for each reading works.
In particular simultaneous readings suffice, or the whole word can
be read at the starting site of ray 22 using delays `22 − r(i)`.

[conditional](../../../Rule30/CompassBorrowRead.lean) proves that the same
literal flag used by the parity write subtracts zero or one from
the decoded signed word at **every** requested precision. This
calibration is for readout. The zero flag and its immediate action
on P are physical cells independent of that decoding. The
higher-digit representation does not establish a separate causal
wire from W to every high digit.

## Verification

```sh
lake build Rule30.CompassBorrowRead
python3 -m unittest tests.python.compass.test_compass_borrow
python3 -m research compass_borrow 0 -1 --rounds 16
```

[The replay](compass_borrow.py) checks the raw gate, both calibrated
readers and the stationary test. Its search uses representatives
of returning exterior traces with their cyclic shifts.
[The tests](../../../tests/python/compass/test_compass_borrow.py) include all sixteen
local settings of A, P and the ray-21 cell, both diagnostic edits
and comparisons of successive full patches. The finite replays
supplement the Lean proofs for arbitrary signed inputs and times.
