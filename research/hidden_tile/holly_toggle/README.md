# Toggle gives the three-slot FIFO a programmable admission cell

[Watch the admission cell](https://rule30.computer/#circuits?demo=growth&mode=vote&t=66987)

A fixed cell now receives **any Boolean function of the three queued bits**
once per turn. One program can rotate all three bits indefinitely. Another
computes an XOR on every turn, visits all seven nonzero triples, and keeps a
stationary clock running. A single missed write on that cycle can stop it.

The queue still holds **three bits**. This is a finite feedback machine.
An unbounded queue and a faithful universal tag simulation remain open.

## What to watch

Let `P = 69,537` ticks. On turn `k` the following are ordinary Rule 30 cells.

| Tick | Site | Meaning |
| --- | ---: | --- |
| `P k` | 4 | complement of head H |
| `P k` | 6 | waiting bit W |
| `P k` | 7 | newest bit C |
| `P k + 1,291` | −850 | high unless HWC is 000 |
| `P k + 66,987` | 1,184 | admission V = f(H,W,C) |
| `P (k + 1)` | 4, 6, 7 | complement of W, then C and V |

The unchanged orbit computes every V. No software supplies the result at
that tick. The table f can change between turns according to the initial
program. Each of its 256 possible settings takes the same time. Setting
`f = H` preserves every triple over each three-turn cycle.

The scheduled samples illustrate the operation. The physical alarm is a
separate result. A fixed vertical word at −850 and a fixed spatial word
both occur exactly at `P k + 965` when that turn begins in 000. The proof
checks all possible start ticks, including ticks between turns. For a
repeating program that never visits 000, the complete trace at −850 is
periodic. For a fixed ultimately repeating program, one pair of periodic
backgrounds works for all initial triples. An arbitrary infinite sequence
of tables has no such periodicity guarantee.

## Try it

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_toggle 100 0x3c 0x3c 0x3c 0x3c 0x3c 0x3c 0x3c --scan
python -m research hidden_tile_holly_toggle 100 0x3c 0x3c 0x3c 0x3c --scan --flip 0
TOGGLE_FULL=1 python -m unittest discover -s tests -p test_hidden_tile_holly_toggle.py
```

Bit `j` of each mask is the new bit for the logical triple with binary value
`j = 4H + 2W + C`. Thus `0xf0` rotates and `0x3c` computes `H XOR W`.
The first replay gives

```text
100 → 001 → 010 → 101 → 011 → 111 → 110 → 100
```

All seven writes are computed from live data. Their values are
`1 0 1 1 1 0 0`. Site −850 has period 69,537 even though the data take
seven turns to return. The second run tests causation by flipping only
site 1,184 at tick 66,987 after reading it. It follows the original orbit
up to that edit and ordinary Rule 30 from the edited row onward. The first
return now holds 000, which persists forever under XOR. The first detected
word starts at tick 70,502. This diagnostic intervention is external.

## How the input cell works

The middle 18 commands of the return path use ten copies of 327684,
then 338699, 280555, then six copies of 327684. Eleven ticks into 338699,
one physical bit chooses between two outputs in the same row of this table.
The numbers are Holly packet labels. Each pair is ordered low, high.

| Waiting bits WC | Incoming labels | Outgoing labels |
| --- | --- | --- |
| 00 | 4, 5 | 6, 4 |
| 01 | 6, 3 | 1, 7 |
| 10 | 0, 1 | 5, 0 |
| 11 | 7, 2 | 3, 2 |

All eight labels remain distinct under the ordinary gate. Replacing that
one bit with either value preserves WC, every unread western command and
the ability to continue. The eastern exterior may be arbitrary. Each of
the 16 incoming-label and replacement combinations has a Lean certificate.

A fixed permutation orders the four pairs by WC and puts H in the low or
high position. One 99-command key per pair either keeps H, inverts it,
forces zero or forces one. These independent choices implement every
three-input Boolean function. A final permutation restores the queue
encoding. The four keys, the gate, and two 189-command permutations cost
`396 + 18 + 378 = 792` commands, fitting the existing return interval.

## Lean verification

All names below live in `Rule30.HiddenTile.Holly.Home.Toggle`.

- [Core](../../../Rule30/HiddenTileHollyToggleCore.lean) and
  [Pin](../../../Rule30/HiddenTileHollyTogglePin.lean) certify the raw gate.
- [Keys](../../../Rule30/HiddenTileHollyToggleKeys.lean) and
  [Turn](../../../Rule30/HiddenTileHollyToggleTurn.lean) establish `Round.pin`,
  `Round.write` and `Round.returns` for arbitrary tables.
- [Run](../../../Rule30/HiddenTileHollyToggleRun.lean),
  [Queue](../../../Rule30/HiddenTileHollyToggleQueue.lean) and
  [Period](../../../Rule30/HiddenTileHollyTogglePeriod.lean) prove recurrence,
  rereading three turns later and periodic exteriors. Under rotation
  `edited` shows one replaced bit returns every third turn indefinitely.
- [Alarm](../../../Rule30/HiddenTileHollyToggleAlarm.lean) and
  [Clock](../../../Rule30/HiddenTileHollyToggleClock.lean) prove both detector
  equivalences and the oscillator theorem.
- [Example](../../../Rule30/HiddenTileHollyToggleExample.lean) proves the seven-state
  cycle and the effect of a missed write at any return to 100.
