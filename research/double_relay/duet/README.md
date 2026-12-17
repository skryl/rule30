# Two FIFO writes feed the next two writes

One fixed Rule 30 program generates two successive bits, preserves
them across an arbitrary older word, reads both into adjacent raw
cells, and writes a new two-cell value. **Those new cells determine
the next two singleton writes.** The cycle repeats forever at the
same sites. The ordinary run has no interventions.

The concrete program increments a two-bit word. The first bit a is
least significant. The second bit b toggles on the carry from a.
Thus 00 → 10 → 01 → 11 → 00, with all four initial pairs accepted.
Changing a single cell at either singleton write, or at either one
of the two subsequent guarded pairs, changes the later stream.

## Source and stationary observations

Use the [KillPin cyclic tag source](../kill_pin/README.md) with
initial word R(a)R(b)D1, where R(c) is c followed by its complement.
The first four deletions leave D1ab. After the older D and 1 pass,
the two generated bits and a 1 produce a payload of length 1, 2, 5
or 6. The rule at its last high can refill the queue with R(u)R(v)M1
or leave it empty after padding. D and M are arbitrary words of the
same length r. Only the first round uses D. All 625 maps from ab to
a new pair or exhaustion are supported.

There are r + 14 source steps and P = 4r + 16 physical slots per
round. Slot n starts at tick 7807n. The opening writes of round k
occur on site **−301** at offset 663 in slots Pk + 2 and Pk + 5.
At slots Pk + 4j + 6 through Pk + 4j + 9 the same pin gives a,
a XOR d, a, b for the jth older bit d. The overwritten history of
a prior round is unnecessary. The FIFO reads at slots Pk + 4r + 7
and Pk + 4r + 8 give a, b in the original order.

The final slot of each round, numbered P(k + 1), uses the same
command block on every visit. Its timings are relative to slot start.

| Tick | Sites | Observation |
|---:|---|---|
| 663 | −308 through −301 | Eight-cell packet selected by the current pair |
| 673 | −310, −309, −308 | a, b, 1 |
| 689 | −320, −319, −318 | NOT a, b XOR a, 1 |
| 754 | −350 through −343 | One of four distinct receiving packets |
| 884 | −410 through −403 | Restart label or exhausted label |
| 1339 | Starting at −5006 | Stationary Flash word for that label |
| 7807 | Station starting at −2 | Next opening and its unread program |

The 884-tick packet and Flash detector are common to all slot types.
At **every physical tick**, the label-zero word starting at −5006
matches exactly at 7807n + 1339 for slots whose source round has
emptied. Thus its eventual occurrence is equivalent to cyclic tag
halting in this family, including nonhalting orbits with infinite
silence. The detector needs no knowledge of the slot number or r.
The timed observations above describe the internal computation.

## What determines the next pair

Two six-cell commands of value 16 each take five ticks to expose
the first pair. The next 26 cells to its west have low-first value
18964. Lean splits this transfer into operations of 20 cells and
11 ticks, then six cells and five ticks. The result is exactly
u = NOT a and v = b XOR a. The receiver uses the five commands
23793, 461457, 140453, 140453, 140453. It emits packet labels
1, 3, 2, 4 respectively for uv equal to 00, 10, 01, 11.

A final ten-command map sends that packet to the next opening
label. In the increment program this map simply encodes uv. For
a general restart table f, its destination is the opening label of
f applied to the inverse increment of uv. The inverse is part of
the fixed lookup table. Exhaustion remains absorbing by routing a
halted input to a rejected pair whenever one exists.

At each guarded pair the **entire row strictly west of the two bits
is shared** among choices given the same continuation. The entire
strict east of the guard can be discarded. Independently setting
either or both bits still changes the receiving packet as predicted.
An alternate 13-cell receiver also computes any of the sixteen Boolean
functions in nine ticks from the first guarded pair.

A stronger causal test changes each singleton separately four ticks
before its write. Both edits target site −301 at offset 659 in slots
Pk + 2 and Pk + 5. The second edit acts on the evolving first run.
For any desired pair, flip precisely the differing digits. Every older
bit is recovered unchanged, the two FIFO reads give the desired pair,
and the arithmetic unit writes its increment. Its receiver starts the
correct later rounds, even if a non-surjective restart table could
never have produced that desired input earlier.

## Proofs and replay

The Lean namespace ends in `Admission.Fresh.KillPin.Duet`.
[DuetRun](../../../Rule30/DoubleRelayDuetRun.lean) proves the encoding,
input agreement outside −2 through 31, and all-tick alarm.
[DuetRead](../../../Rule30/DoubleRelayDuetRead.lean) decodes every source head.
[DuetContact](../../../Rule30/DoubleRelayDuetContact.lean) gives the guarded
interventions. [DuetFifo](../../../Rule30/DoubleRelayDuetFifo.lean) proves
`intervened` for arbitrary older words and late edits.
[DuetCount](../../../Rule30/DoubleRelayDuetCount.lean) proves `feedback`,
`quiet`, `edited` and `outgoing` for the four-cycle on the same orbit.

```sh
lake build Rule30.DoubleRelayDuetCount
python3 -m research double_relay_duet '' --rounds 4
python3 -m research double_relay_duet 1 --pair 00 --flip A --flip B
python3 -m unittest discover -s tests -p test_double_relay_duet.py
```

The first replay goes through all four pairs and then writes 00
again. The second changes the original 00 writes into 11, preserves
the older 1, and writes 00 next. The pins A, B are the two earlier
singleton interventions. Pins a, b change the raw input and u, v
change the raw output. The Python replay uses a finite cone of the
requested run. Its optional `--every-tick` checks every Flash word
against every tick. The infinite result is the Lean proof.

The live store here is still two bits. The older words are compiled
into the program and the variable payload is padded to a common
duration. Extending this to an unbounded number of independently
generated pending symbols on a common program remains open.
