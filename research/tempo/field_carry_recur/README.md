# Two generated tag heads return to the same sites forever

The [faster detector](../../quick/chime/README.md) observes the same pulses
and completes its report 8,127 ticks after the live marked reply.
The figures below are for the original detector.

The stationary alarm watches **one column, site −8720**. On every
tick check for two copies of the [Oak word](../../hidden_tile/oak_detector/README.md)
starting 149221 ticks apart. A report is complete at the final bit
of the second copy. The gap is free. There is no phase check or
list of candidate dates in the observer.

Every marked cyclic tag command in this construction has one report
and every report comes from such a command. The marked bit on site
−1066 at its actual second Queue launch is followed **39418 ticks
later** by the completed report. The gate keeps returning to the
same two physical launch windows indefinitely. On the growing suffix,
the sensor itself has least period 298442. The two consecutive halves
differ at just three positions.

## Literal tag table

Write z(n) for n zeros. Set L(0)=16 and L(1)=32. Define

```
P(b)   = b (1−b) z(L(b)−2)
B(a,b) = a b z(L(b)−2)
H      = B(0,0) B(1,0)
```

There are 32 phases. The marked command is phase 25 on a one.
All unspecified appendants are empty.

| Phase | Appendant |
| --- | --- |
| 0, 1, 2 | B(0,1), B(0,0), H |
| 3, 4 | P(0), P(1) |
| 5, 6 | 001 z(37), z(16) |
| 9 | H |
| 16, 17, 18 | B(1,1), B(1,0), B(1,0) |
| 24, 25 | HH, H |

For m bits start at phase zero with m words of length 32. In each
put the complemented data bit at offset 3 and the data bit at offset
4. Next put one word with a one at offset 5. Then use m words with
the complemented bits at offset 6. Every other position is zero.

The first pass writes P blocks, a guide and padding. The second
pass writes B blocks with the running state as the first head.
The third pass starts at step 96m+72. At each pair B(a,b) its
first phase is 8+16a. A zero operand changes the next state, and
a one preserves it. This is XNOR(a,b). The second command marks
exactly on the pair 11. After the data the machine reaches a
nonempty string of H words. Each generation doubles its length.
Every subsequent occupied head still has a real Queue contact.
The physical operand is zero on that suffix and the first head
alternates forever.

## Physical recurrence

The field uses [Carry](../field_carry/README.md) gate 9. The operands
are the original bits at offset 4 followed by zeros forever. There
is no selector sequence in the installer. Relative to each turn
of 149221 ticks the physical schedule is

| Tick | Site | Reading |
| --- | --- | --- |
| 0 | 0 | Incoming state a |
| 1100 | −1063 | Complement of the first head in the Queue parse of [a,b] |
| 1100+d | −1067+d | Second raw tap b in the parse of [b] |
| 1100+d | −1072, −1071 | a and the complement of b |
| 1100+d | −1066 | a AND b |
| 1668 | −1181 | Issued XNOR bit |
| 1670 | −1183, −1182 | Complement of the result and high guard |
| 9184 | −8697, −8696 | Same pair ready for the eastbound return |
| 9229 | −8720 | Start of the Oak word if this result is high |
| 149221 | 0 | Result returned as the real first head of the next job |

The delay d is one tick on a high first head, three on a low one.
It is the actual first Queue wait. The arithmetic return reuses
the 140037-tick Oak drive. Only the one-bit result is retained
between turns. The source stores a much longer tape. Its filler
zeros and block counts are handled by the proof of correspondence.

The input family of n ones, a zero, b and q zeros has a single
report at 149221(n+1)+40519 when b is one, and none otherwise.
Keep n+q fixed for equal lengths. Flip either raw head on turn
n+1. Every later first head and wait changes. The single report
appears or disappears. Two changes restore the verdict. These are
diagnostic copies. The ordinary run has no interventions.

## Limits and replay

For each input the infinite installation has a blank east and a
provably ultimately periodic west. Its western period can depend
on the input. Each coordinate is given by a terminating inverse
calculation. The first two passes are accounted for at source
level. The launch correspondence begins on the third pass. It
covers each generated pair, with fresh two-symbol Queue jobs.
The marked language is regular. Only the original operands can
be high, so no mark is possible after the last such operand.
The infinite renewal is genuine, but the preloaded operands and
one-bit state do not implement arbitrary cyclic tag storage.

Import `Rule30.CompassBellCrestTempoFieldCarryRecurTagClock`.
Names below are relative to `Queue.Flare.Carry.Recur`. See
`Loaded.facts`, `Loaded.report`, `Loaded.renewed`, `Tag.interpreted`,
`Tag.every`, `Tag.occurrence`, `Tag.detects`, `Tag.exterior`,
`Tag.grows`, `Tag.dates`, `Tag.discrepancy`, and `Tag.least`.

```sh
make preload_fast orbit_fast
python3 -m research compass_bell_crest_tempo_field_carry_recur 01 3
python3 -m research compass_bell_crest_tempo_field_carry_recur 01 3 --edit 1 0 1
python3 -m unittest discover -s tests -p test_compass_bell_crest_tempo_field_carry_recur.py
```

For 01 the raw mark is at 150322. The word starts at 9229 and
158450. The report finishes at 189740. The replay uses a finite
exact cone covering all samples through 41000 ticks into the
last requested turn, and independently steps the literal table.
Numerical reports time the completion of the temporal test. Raw
samples are taken immediately before same-tick diagnostic flips.
