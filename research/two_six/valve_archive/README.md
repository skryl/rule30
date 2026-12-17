# A live Y-to-X transfer on one unmodified Rule 30 orbit

The [dual observer](../valve_dual/README.md) can transfer an earlier
Y predicate to a later X decision. This protocol never edits a
cell. It uses simultaneous equality at a pair of live taps. The
same fixed sequence works for both branch outcomes, with no expected
bit, arrival tick or copied digit supplied to the receiver.

As in the other moving observers, clock dividers, probe routing,
equality comparisons and sequencing remain external. This gives a
causal transfer and a countdown experiment. It does not yet give
an autonomous two-counter machine.

## The transfer

Number the discovered taps from east to west in the moving frame.
To copy source j to receiver i, where j < i, start a divider on
tap i−1. At each positive carry compare the two current cells.
Take the first equality.

Every earlier tap returns at a carry. The receiver has the opposite
value on each successive carry. Consequently the transfer takes
exactly `2^i` ticks if the two bits initially differ, or `2^(i+1)`
if they initially agree. The first case changes the receiver while
preserving the preceding record. The second preserves the receiver
too. No supplied date is needed for either case.

Lock the new receiver. The subsequent alignment requests compare
each requested bit directly to the corresponding earlier tap on the
same tick, followed by three high sentinel bits. This transfers
arbitrarily many archived digits without buffering the source
digits. The current label is retained.

## An unbounded loop

Use this four-instruction table and the ordinary initial registers
`X=0, Y=y`.

| Label | Instruction | Positive or unconditional exit | Zero exit |
| --- | --- | ---: | ---: |
| 0 | INCX | 1 | |
| 1 | DECX | 3 | 2 |
| 2 | DECY | 0 | 3 |
| 3 | HALT | | |

The ordinary program stops after two instructions for every input.
Insert the equality transfer after INCX. Its receiver is the new
X-zero site, initially low. Its source is the earlier Y-positive
site. Mirror all remaining archived data bits, skipping the newly
locked bit.

| Earlier Y | Old low symbol | Transferred low symbol | New X | DECX exit |
| --- | ---: | ---: | ---: | ---: |
| Zero | 3 | 2 | 2 | 3 |
| Positive | 5 | 5 | 0 | 2 |

In the zero case symbol 2 encodes digit 4 and the higher digits
are zero. In the positive case the original digits of `3^Y` are
unchanged. The DECY detour therefore returns exactly `X=0, Y=y−1`.
The observer repeats the same round until the physical alarm is high.
Counting the first round as 0, the unique high alarm occurs at y.

## Verification

The Lean namespace is `Rule30.Two.Six.Valve.Archive`.

| Theorem | Result |
| --- | --- |
| `Flight.exact`, `Flight.transfer` | First matching carry, raw bit transfer and protected prefix |
| `mirror`, `copy`, `reload` | Simultaneous equality implements the complete archive copy |
| `restore`, `Delivered.wire` | General earlier-record restoration with a compatible protected prefix |
| `Route.effect`, `Route.read` | Full register semantics and the actual next X decision |
| `Loop.Round.wire` | Source and receiving cells at absolute space-time coordinates and the actual conditional exit |
| `Loop.correct`, `Loop.full` | Row-only observation iff the round index equals the input, with all earlier rounds and their physical alarms |

```sh
lake build Rule30.TwoSixValveArchiveLoopResult
python -m unittest discover -s tests -p test_two_six_valve_archive.py
python -m research two_six_valve_archive
python -m research two_six_valve_archive --y 1
python -m research two_six_valve_archive --y 2
```

The executable fixtures use eight leading taps, a short archive
and a real INCX output digit. They exercise both transfers and a
nonzero higher digit.

| Y | Carries | Transfer ticks | Final tick | Delivered symbols |
| ---: | ---: | ---: | ---: | --- |
| 0 | 2 | 4,096 | 960,768 | 2 |
| 1 | 1 | 2,048 | 570,112 | 5 |
| 2 | 1 | 16,384 | 44,397,312 | 5, 3 |

The complete four-label run is proved in Lean. It was not replayed
at full physical scale. Even its shortest key needs 49 taps before
the first dispatch. The `--full` driver enforces the selected
`--max-rays` budget. Physical costs grow exponentially in tap count.
