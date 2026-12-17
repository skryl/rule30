# Three physical queue bits at fixed sites

[Watch the write at tick 11](https://rule30.computer/#circuits?demo=growth&mode=triplet&t=11) ·
[Read the new pair](https://rule30.computer/#circuits?demo=growth&mode=triplet&t=33) ·
[Block one write](https://rule30.computer/#circuits?demo=growth&mode=triplet&word=011%2F24&t=54) ·
[Why the flags fail at length four](../triplet_limit/README.md)

**Triplet** implements the cyclic tag table **(ε, 01)** on all
15 initial tapes through length three. Each command takes eleven
ordinary Rule 30 ticks. The head is always at site **23**.
The second item is at **22** and the third at **19**, when present.

Watch **site 3 at every tick**. The clock repeats `10101111100`.
When the queue first empties, the first extra high follows exactly
**21 ticks later**. This completes `11101` for the first and only
time. The same tick displays `11011` across sites 0 through 4.
Neither alarm needs an address, a command number or a time limit.

## Write behind an older item

The first instruction pops one bit. The second pops one bit
and appends 01 if the bit was one. Repeat until empty.
Here a and c are independent input bits.

| Tick | Tape on input a1c | What happens |
| ---: | --- | --- |
| 0 | a1c | Delete a. |
| 11 | 1c | Delete 1 and append 01. |
| 22 | c01 | Read the original third item at the head. |
| 33 | 01 | Read the generated zero. |
| 44 | 1 | Read the generated one. |
| 55 | ε | The tape is empty. |
| 76 | | Site 3 completes 11101. |

Change **one cell at tick 11** on a separate copy. For a10,
flip site 23 to make the head zero. For a11, flip either 11 or
24. Both tape items remain one, but the write gate changes.
In all cases the tape is c at 22, empty at 33 and the alarm
arrives at 54. The ordinary runs have no edits or resets.

For a0c the two choices of c differ only at site 19 initially.
Site 22 at tick 11 and site 23 at tick 22 contain that bit.
On 000 and 001 a separate change at site 22 at tick 11
also reverses the later head. Both still empty at tick 33.

## All outcomes

| Input | First empty | Site 3 report |
| --- | ---: | ---: |
| ε | 0 | 21 |
| 0, 1 | 11 | 32 |
| 00, 10 | 22 | 43 |
| 01, 11 | Never | Never |
| 000, 001, 100, 101 | 33 | 54 |
| 010, 011, 110, 111 | 55 | 76 |

On both live runs, at tick 11 + 22k the tape is 1. At
22 + 22k it is 01. This alternation and the uninterrupted
eleven-tick oscillator are proved for every k.

## Inspecting the queue

The marker `001` across sites −2 through 0 identifies the command
boundaries through the first empty tape, or forever on a live run.
Only the internal tape readout needs these steps.

1. Pack sites 7 through 18, with site 7 the lowest bit. A match to
   any of these low-prefix tests means empty. The first entry is
   the number of bits and the second is the value.

   ```
   (5,4) (5,21) (6,61) (7,5) (8,52) (8,244) (9,106) (10,116) (12,362)
   ```

2. Otherwise read the head at 23. A low at 21 means a second item
   at 22. In that case, sites 12 and 14 both low mean a third
   item is present at 19.
3. Append 01 exactly when 23 is high and 11 and 24 disagree.

The [codebook](quick_stop_triplet.py) installs a 55-cell patch
between the same period-143 western field and a blank eastern
tail. Besides the three literal bits it uses input-dependent
supporting cells. This finite codebook and fixed table still
leave unbounded storage open.

## Verification

The namespace is `Rule30.Quick.Stop.Free.Port.Triplet`.
[Step](../../../Rule30/QuickStopTripletStep.lean) gives the readout,
write gate and cyclic tag transition. [Time](../../../Rule30/QuickStopTripletTime.lean)
proves the timing of the alarms.
[Code](../../../Rule30/QuickStopTripletCode.lean) gives the encoding and
simulation. [Contact](../../../Rule30/QuickStopTripletContact.lean) and
[Result](../../../Rule30/QuickStopTripletResult.lean) prove the three-bit
shift, the separate interventions and the recurring pair.

```sh
lake build Rule30.QuickStopTripletResult
make orbit_fast
python -m research quick_stop_triplet --turns 100 --edits
python -m unittest discover -s tests -p test_quick_stop_triplet.py -v
```
