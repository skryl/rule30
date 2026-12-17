# Cadence Parity

**A bit generated during execution can change whether the clock ever breaks.** This fixed two-input board runs the cyclic tag table `(001, 01, ε)`. Both input bits matter. Site 3 alone announces a halt on equal inputs. On unequal inputs it keeps the same eleven-tick rhythm forever.

| Input | Empty after this many commands | Contact with empty tape | Sole site 3 alarm |
| --- | ---: | ---: | ---: |
| 00 | 2 | 23 | 43 |
| 01 | Never | None | None |
| 10 | Never | None | None |
| 11 | 12 | 134 | 153 |

The alarm is the first clock discrepancy and the sole occurrence of the temporal word `11101`, with the last bit at the listed tick. After the break every block of 45 readings has a disagreement eleven ticks apart. The [all-time result](../../../Rule30/QuickStopCadenceParityResult.lean) covers all four autonomous orbits.

## Two different writes meet

On input `11`, the first command appends `001`. The second appends `01` behind that string. The queue now contains five generated bits. The final bit of the first write reaches the head at tick 50 with the second write still waiting behind it.

| Command | Tick | Queue before the command | Appended string |
| ---: | ---: | --- | --- |
| 0 | 2 | 11 | 001 |
| 1 | 17 | 1001 | 01 |
| 2 | 23 | 00101 | ε |
| 3 | 35 | 0101 | ε |
| 4 | 50 | 101 | 01 |
| 5 | 56 | 0101 | ε |
| 6 | 68 | 101 | 001 |
| 7 | 83 | 01001 | ε |
| 8 | 89 | 1001 | ε |
| 9 | 101 | 001 | ε |
| 10 | 116 | 01 | ε |
| 11 | 122 | 1 | ε |
| 12 | 134 | ε | Halt |

On a **separate copy** of this run, flip only the raw head at site 27 on tick 50. The decoded queue changes from `101` to `001`. The trailing `01` survives. The append at tick 50 disappears. At tick 56 the queue is `01`, and it cycles through `01 → 1 → 001 → 01` indefinitely. The original site 3 alarm at 153 disappears forever. [Lean checks the single-cell comparison](../../../Rule30/QuickStopCadenceParityCausal.lean) including all earlier contacts and the infinite future. The changed orbit receives no other edits.

This demonstrates that the generated head site can affect the physical outcome in this case. It does not give a general mechanism for sending such changes from a growing tape.

## Four observed columns, at most five ticks

Start at tick 2. Two consecutive samples of site 3 select the active site, the appendant for a one, and the number of ticks from the start of this contact to the next one. A zero always deletes the head without appending. An empty tape ends the sequence.

| Site 3 now and next | Raw head site | Append on one | Wait |
| --- | ---: | --- | ---: |
| 10 | 30 | 001 | 15 |
| 11 | 27 | 01 | 6 |
| 01 | 29 | ε | 12 |

The [external reader](../../../Rule30/QuickStopCadenceParity.lean) uses at most five data samples from sites 27, 29 and 30 within the same five-tick window to decode the full tape. Even the shortest interval between contacts is six ticks. The decoder receives no input bits or command number, needs no later contact, and never changes the running row. The clock samples select the interpretation of the data. This establishes synchronization, leaving open whether the clock drives the data sites. The physical halt observer ignores the table and the contact schedule.

## Loading and limits

Install the [Quick Stop western field](../free/README.md) through site 0. Pack `0x3a24f98899a5a8e` eastward with its low bit at site 1 and zeros beyond its high bit. Put the first input at site 29 and the second at 27. These are the only input-dependent sites. An AVX512 search compared candidate supports, contact phases and pin readings against this finite program offline. Loading an input uses no evaluation of the program. The [layout and orbit certificates](../../../Rule30/QuickStopCadenceParityCheck.lean) verify the same board for all four inputs.

The program and input size are fixed. The longest reachable tape has five bits. An unbounded queue with autonomous writes, conditional rereads and an alarm triggered only by actual exhaustion remains open.

```sh
python -m research quick_stop_cadence_parity
python -m unittest discover -s tests -p test_quick_stop_cadence_parity.py
lake build Rule30.QuickStopCadenceParityCausal
```

The [raw replay](quick_stop_cadence_parity.py) checks finite windows. The [recurrence proof](../../../Rule30/QuickStopCadenceParityLoop.lean) supplies the infinite continuation.
