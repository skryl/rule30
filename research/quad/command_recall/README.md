# A stored answer determines a later data enable

A [cyclic Rule 30 program](../command/README.md) reads site 7. After the
flag has been reset and twelve more gates have read one, site 7 sees
the complement of the first answer. That bit becomes the next gate's
enable. Lean verifies the ordinary runs and the effects of changing
just the issued answer or just a designated intervening record.

Use prior 1, data word 96162753576803048 + d and a cyclic program of
fifteen instructions. The second instruction is set. All fourteen
others are imply. The input d is the low data bit at site 7, and the
highest occupied site is 63.

| Tick | Ordinary run |
| ---: | --- |
| 0 | Site 7 holds d. |
| 8 | Site 1 holds d. |
| 280 | The set gate returns 1 for either d. |
| 544 | The flag is reset to 1. Site 537 holds NOT d. |
| 544 to 3536 | Twelve consecutive data observations at site 7 are all 1. All twelve results at site 1 are 1. |
| 3808 | Site 7 holds NOT d. |
| 3816 | Site 1 holds NOT d. |
| 4080 | Site 6 holds d. The gate uses site 7 exactly when d is 0. |

The fixed 40-site detector watches imply with prior 0. It has no
earlier report and fires at tick 4080 exactly when d is 1. For d = 0
the theorem leaves the later reporting time open.

## Two diagnostic writes

At tick 8 replace only the answer at site 1 by s. Run freely for
536 ticks. The record at site 537 is the complement of s for either
original d. This is the rightmost difference between the two
diagnostic copies with s = 0 and s = 1.

At tick 544 replace only that record by b. Leave the rest of the row
as it actually evolved. For **all eight triples** of d, s and b, the
twelve common reads and results remain one. At ticks 3808 and 3816
site 7 and then site 1 carry b. The gate at 4080 can use its data
exactly when b is one. The fixed detector reports then exactly when
b is zero. All earlier ticks are silent.

Thus an isolated change to the early answer changes the record and
reverses the later reading. Restoring only the record restores the
reading in spite of all other differences left by the early change.
The ordinary run is the case s = d and b = NOT d. Neither write is
required on that run.

This is a single return with a verified record. A recurrent queue
would need the same behavior for every following address on one run.

## Replay and proofs

```sh
python3 -m research quad_command_recall --data 1
python3 -m research quad_command_recall --data 1 --send 0
python3 -m research quad_command_recall --data 1 --send 0 --record 0
python3 -m research quad_command_recall --check
```

Import `Rule30.Quad.CommandRecallAlarm`. The main names under
`Rule30.Quad.Command.Recall` are `sequence` and `unedited` for ordinary
results and timing, `wrote` and `rightmost` for storage, `controls`
for the subsequent gate, `first` for the diagnostic detector, and
`real` for equality to an unmodified run.
