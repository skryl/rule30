# Mixed inputs with a stationary exhaustion signal

For larger Track programs, [Plate](PLATE.md) displays substitution plus
the next thinning. [The mask detector](MASK.md) connects a raw lead
cell to the stationary train with one command per input value.

See [the moving cursor](SWITCH.md) for the generated register at each
letter and a one-cell change that gives the complete epoch-three
display and alarm of an altered source.

See [generated records and their causal effect](RECORDS.md) for the
earlier observation at ticks 0, 1 and 54 and complete record changes
that reverse the stationary signal.

The [streamed phase experiment](LOOM.md) has a version where the pulse
means **the source cyclic tag system eventually runs out of tape**.
The eight appendants are fixed. Any binary input of length L uses
exactly 16(L + 1) raw source bits, with one freely writable bit per
letter. For positive L, half the words halt and half grow forever.

This is a restricted, decidable family. Its halting law is parity.
Rule 30 produces three epochs of raw output and a permanent physical
verdict. The proof does not feed an unbounded sequence of newly
emitted tapes back into the system.

## Why this source really halts

Start the [Track program](../../../Rule30/TrackSpoolSource.lean) at
phase 4. Use a ticket `0000000b` for each bit b in the following list.

1. Begin with two high tickets.
2. For each input letter b, add one high ticket and one ticket b.

Every high ticket selects appendant 3, producing X1 = `01000000`.
A low ticket produces nothing. With C = 2 + L + the number of ones,
the literal tag execution has these configurations.

| Epoch | Phase | Raw tape |
| --- | --- | --- |
| 0 | 4 | The 2(L + 1) tickets |
| 1 | 4 | C copies of X1 |
| 2 | 4 | C copies of `(Y0 Y1)² 0000`, with Y0 = `00100000`, Y1 = `00010000` |
| 3 | 4 for even C, 0 for odd C | 2⌊C/2⌋ copies of X0 X1, with X0 = `10000000` |

A 36-bit section of epoch two shifts the running phase by four. Starting
at phase 4 it produces nothing, starting at phase 0 it produces two X0 X1
pairs. The final phase at epoch three now decides the outcome. At phase
4 this positive pair count doubles every two epochs. At phase 0
thinning the pairs leaves just zero letters, which drain. Thus odd C,
equivalently an odd number of zero input bits, gives actual exhaustion.
[Shuttle.halts](../../../Rule30/LampStopShuttle.lean) proves both directions.

## One physical orbit

The [board](../../../Rule30/LampStopShuttleBoard.lean) starts a
[trit register](../trit_latch/README.md) in state 1. Each high ticket
uses command sequence `00000201`, each low ticket uses `10001010`.
High tickets invert the bit and low tickets preserve it. One last
swap `0` gives the alarm the positive polarity for halting. There
are m = 16L + 17 packets and T = 216m ticks to the receiver.

The entire western receiver at and west of site −T is identical for
all words of this length. The tails have periods 816 and one.
[Shuttle.probes](../../../Rule30/LampStopShuttleSites.lean) proves that
on **every** input, any set of fewer than L selected initial cells is
compatible with both outcomes. In particular the encoder cannot put
the decision at one known initial site for L greater than one.

All slot locations are set by length. For ticket k, numbered from zero,
let A = 1 + 110m − 326(8k + 1). The front three observations are
simultaneous rows. All padding consists of distinct physical cells
within each slot. The projection keeps every input ticket and removes
entirely vacant slots on later rows.

| Epoch | Tick | Marks within each slot |
| --- | --- | --- |
| 0 | 0 | A + 90 |
| 1 | 10 | A + 10 + 90 |
| 2 | 60 | A + 60 + each of 79, 88, 89, 90 |
| 3 | 216(8k + 7) | Register offsets 1, 2, 5, 11, beginning at site 1 + 110(m − 8k − 7) |

Epoch three in this construction is a stream. At the seventh checkpoint
of each ticket, register state 2 identifies a high ticket preceded by
an odd number of high tickets. Its four raw marks select the two X0 X1
pairs. The final phase appears at site 119 at tick 216(m − 1).
See the [simultaneous rows](../../../Rule30/LampStopShuttleRows.lean)
and [streamed epoch](../../../Rule30/LampStopShuttleLate.lean).

## What to watch

Check sites −6 through 1 for `00101011` on every tick starting at zero.
For a halting source the hits occur at T + 21 and then every 17 ticks
forever. Otherwise the detector remains silent forever.
[Shuttle.result](../../../Rule30/LampStopShuttleEdit.lean) combines
the physical observations, exact cyclic-tag executions, pulse timing
and initial probe bound. No time, phase or tape decoder is needed to
observe the signal.

Two comparisons run on separate copies.

- Reassign any subset of the one-cell ticket marks at tick 0 or the
  X1 marks at tick 10. Every consequent slot up to and including
  epoch two follows the replacement word, including each of its four
  Y marks and all padding. [Shuttle.route](../../../Rule30/LampStopShuttlePatch.lean)
  proves this statement through tick 60. It does not establish that
  these edits also update the later trit protocol.
- Site 7 is low at T and T + 1, then takes the epoch-three phase bit
  at T + 2. Changing only this new value reverses the entire future
  pulse train. This second comparison leaves the previously observed
  tag data intact.

| Input | Raw bit lengths at epochs 0, 1, 2, 3 | First empty epoch | Stationary hits |
| --- | --- | --- | --- |
| 01011 | 96, 80, 360, 160 | Never | Never |
| 00101 | 96, 72, 324, 128 | 15 | 20973, 20990, 21007, … |

```sh
python -m research.general.lamp_stop.shuttle 01011 --other 00101
python -m research.general.lamp_stop.shuttle 00101 --other 01011
python -m unittest discover -s tests/python/general -p test_lamp_stop_shuttle.py
```

The packed replay checks every detector tick over a finite interval,
samples all raw slots, and independently runs the literal eight-appendant
interpreter. The theorem covers arbitrarily large inputs and all time.
