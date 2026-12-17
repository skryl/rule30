# A moving queue on every beat of the stationary clock

**Invert the same moving data pin at any one of the first six commands of the live run. The tape empties and site 3 reports exactly once.** On any of the first three laps the first change can also be cancelled at the following command. The running queue resumes and the clock then keeps its rhythm forever.

The live tape repeats every 22 ticks. The same single change still empties the tape on every later lap. From the seventh command onward the stationary clock misses every such change. This gives an exact response window for these comparisons.

## The four ordinary runs

Use the cyclic tag table `(0, 01)`. Each command pops the head. A one appends the current rule. A zero appends nothing. The table advances either way. Start in phase zero.

| Initial pair | Tape at successive 11-tick beats | First empty tick | Site 3 alarm tick |
| --- | --- | ---: | ---: |
| 00 | 00 → 0 → ε | 22 | 175 |
| 01 | 01 → 1 → 01 → 1 → … | Never | Never |
| 10 | 10 → 00 → 0 → ε | 33 | 175 |
| 11 | 11 → 10 → 001 → 01 → 1 → 0 → ε | 66 | 461 |

These are unmodified Rule 30 orbits. Load the [Quick Stop field](../free/README.md) through site zero. Pack `0x148f0c16a5a8e` with its low bit at site 1 and zeros farther east. The two input bits occupy **sites 48 and 45**, in that order. All other cells are identical. An offline AVX-512 search selected the common support. Loading an input requires no trajectory computation.

**The alarm watches only site 3**, on every tick from the start. Look for five consecutive samples `11101`. Until the extra high, this column repeats `10101111100`. On every ordinary input the report occurs if and only if the queue empties. After the report every 45-tick window contains an eleven-tick disagreement.

## A vertical queue reader

Every command takes exactly eleven ticks. Through the first empty tape, the opening four samples `1010` at site 3 identify the beginning of a command. This clock marker is also valid forever on the live input.

At a command starting at tick t, hold the moving reader at **one site, 48+t**, throughout the next five samples, including the first. Its next read location is eleven sites farther east. Those five samples determine the whole tape and the program phase. For example, on input 01 the reader sees `00001` at site 48, then `11110` at site 59. Its next pair is freshly generated.

The [vertical proof](../../../Rule30/QuickStopCadenceDuetVertical.lean) verifies the inversion for all 32 five-bit patterns followed by the fixed right marker and blank tail. The five equivalent horizontal bits are the sites 44+t through 48+t on the first row. The [decoder](quick_stop_cadence_duet.py) uses these as the low-to-high bits of its key. This moving calculation is an external reader. No moving observations or decoded bits are required to recognize the physical alarm.

## One change or two

Use separate copies of input 01. On beat k, tick `11k`, change just site `45+11k`. On even beats this changes the back of 01 to give 00. On odd beats it changes the singleton from 1 to 0. In each case the entire eastern half-line agrees with the corresponding zero branch at every later tick, after translation. Every remaining command is a valid tag step.

| Beat | Tick | Site | First empty | Site 3 report |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 45 | 22 | 175 |
| 1 | 11 | 56 | 22 | 417 |
| 2 | 22 | 67 | 44 | 241 |
| 3 | 33 | 78 | 44 | 241 |
| 4 | 44 | 89 | 66 | 516 |
| 5 | 55 | 100 | 66 | 274 |
| Any k ≥ 6 | 11k | 45+11k | 22⌊k/2⌋+22 | Never |

On a separate copy make **both** changes in the same lap, either beats 0 and 1, 2 and 3, or 4 and 5. The zero written at the first beat reaches the singleton head eleven ticks later. Restoring it to one now restarts the live sequence, including every future bit of the moving suffix. Site 3 stays in phase forever in all three experiments.

The [stream theorem](../../../Rule30/QuickStopCadenceDuetStream.lean) extends the moving write, read and restore operation to any sequence of bits. At each even beat choose the back bit, using the one-pin change for a zero. At the odd beat that bit is available in complemented form at the same moving offset. Restore it to one if needed. Ordinary Rule 30 supplies the next pair. This requires external changes. The theorem for arbitrary streams concerns moving storage. Only the separate experiments above carry the stated alarm guarantees.

## Why later changes fail

The ordinary live run reaches a protected waiting state by tick 792. On beat 36 or later, the changed pin is outside the past light cone of this protected region or leaves it intact. [The limit proof](../../../Rule30/QuickStopCadenceDuetLimit.lean) checks each intermediate beat from 6 through 35 as well. A change during that interval can still affect the receiver and yet leave it permanently quiet. A live receiver for arbitrary distances and unbounded tag storage remain open.

## Verification

[Transitions](../../../Rule30/QuickStopCadenceDuet.lean) and [ordinary alarms](../../../Rule30/QuickStopCadenceDuetSignal.lean) cover the original program. [Switch](../../../Rule30/QuickStopCadenceDuetSwitch.lean) proves the edited queue and the translated half-lines. [Result](../../../Rule30/QuickStopCadenceDuetResult.lean) verifies every single-change date and the three restored clocks. The replay below checks exact finite light cones.

```sh
make orbit_fast
python -m research quick_stop_cadence_duet
python -m unittest discover -s tests -p test_quick_stop_cadence_duet.py
lake build Rule30.QuickStopCadenceDuetResult
```
