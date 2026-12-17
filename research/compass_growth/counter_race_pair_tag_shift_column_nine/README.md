# Nine samples suffice for two optimal site-8 receivers

Each receiver keeps the latest nine raw bits of one stationary
column, site 8. Both give every command head, idle position and
the exact first empty report for the [shift table](../counter_race_pair_tag_shift/README.md).
They differ in the time and memory required for the alarm alone.

| Receiver | Head to report | Empty word alone | First empty report |
|---|---:|---|---:|
| Fast | 3 ticks | 10100101 | 44b+8 |
| Compact | 6 ticks | 1111 | 44b+11 |

Here b = 13(n+1)−2. These bounds hold on the stated family and
at this particular site. The fast report is the earliest possible
for **any causal observer of the column**, given that it must
never announce an empty command before the corresponding read.
Every sliding alarm using seven bits or fewer takes at least
as long as the compact receiver. At either latency an eight-bit
sliding test cannot classify the commands.

## Run the filters

Use the same field as [the single-column construction](../counter_race_pair_tag_shift_column/README.md),
starting one tick earlier. Prepare the input for 92 updates.
The first board of the eleven-sample version follows one update
later. Start both registers empty and append the new raw site-8
sample on **every** tick. Stop when the register ends with the
appropriate alarm word. For other reports require a full
nine-sample register. These are all the command patterns, oldest
to newest, with ? matching either bit.

| Fast first | Fast second | Compact first | Compact second |
|---|---|---|---|
| 000001011 | 000010110 | 001011000 | 000110000 |
| 010100011 | 101000110 | 100011000 | 00100100? |
| 010100100 | 101001001 | 100100100 | 010110000 |
| 010111000 | 101110001 | 111000100 | 11000100? |

The fast head is the complement of the sixth sample. The compact
head is the complement of the third. Otherwise report idle.
Both registers see the same stream from tick zero. The first
three full compact registers are idle, so no delayed start or
scheduling input is needed.

The source program is **(10, 10, ε, 10)**. For 2b copies of 10
the first 8b commands pop a bit. Half of those items come from
writes during the computation. For the input with an extra zero
after 2c pairs, where c = 13(k+1)−2 and 0 ≤ k ≤ n, both alarms
are absent forever. The physical head tick of command i is
5+11⌊i/2⌋+(i mod 2). The first reports appear at 8 and 11.
The physical empty command of a terminating run is at 44b+5.

The previous causal tests survive both filters. At tick 22c+7,
lowering site 11 on a marked run restores the terminating
future. Raising it on the unmarked run suppresses the alarms
forever. This site is outside the observed column. The two
receivers also classify admissions after any phase-0 write
at tick 22j+7 and two-copy changes at tick 11i+6. These are
separate experiments on copies of the unedited orbit.

For n = 0 the last generated pair is written at tick 467,
then read at ticks 478 and 479. The next ordinary command would
read empty at 489. The fast and compact reports end at 492
and 495, with full registers 010100101 and 100101111.

## Sharp bounds

* **Earliest possible report.** The unmarked runs at n and n+1
  give identical histories through tick 44b+7. The longer run
  is still consuming items. Even an observer with unlimited
  memory of the column cannot safely report on the shorter run
  before tick 44b+8.
* **Alarm size.** Every seven-bit word ending before 44b+11
  on the dying column also occurs on the marked control. The
  later seven-bit words use a nine-sample stretch common to the
  incoming packet and the marker approach. Accepting any of
  them gives a false alarm. The [three-bit lower bound](../counter_race_pair_tag_shift_column/README.md)
  applies unchanged after the one extra warmup sample. Four
  samples are therefore minimal for an alarm, and eight are
  necessary to report earlier.
* **Clock size at these delays.** On every terminating column
  the last eight bits are 01001001 at both tick 9 and tick 12.
  The fast receiver owes a second command at 9 and idle at 12.
  The same eight-bit word also ends at tick 20. The compact
  receiver owes a second command at 12 and idle at 20. Nine
  samples distinguish them. This argument concerns fixed tests
  on the latest consecutive samples with no other state.

## What the column forgets

After the first three transition samples the continuing column
is exactly periodic. At each complete following period its
eleven bits are **11000000010**. The proof derives these first
three bits from the preceding protected neighborhood. No extra
assumption about the eastern exterior is required.

For fixed k, the entire infinite marked column is identical
for n and n+d. At the marker the latter ordinary tape contains
**52d more items**. Even a reader with the full future of this
column cannot recover the queue length. The wider
[current-row scan](../counter_race_pair_tag_shift_scan/README.md)
can distinguish these queues. This separates the clock, head
and alarm from a full storage measurement. Arbitrary payloads
and a general cyclic tag simulation remain open.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftColumnNineDirect
python3 -m research compass_growth_counter_race_pair_tag_shift_column_nine 0
python3 -m research compass_growth_counter_race_pair_tag_shift_column_nine 0 --marker 0
python3 -m research compass_growth_counter_race_pair_tag_shift_column_nine 0 --marker 0 --remove
python3 -m research compass_growth_counter_race_pair_tag_shift_column_nine 0 --admit 43
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_column_nine.py'
```

The [proof entry point](../../../Rule30/CompassGrowthCounterRacePairTagShiftColumnNineDirect.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Shift.Column`.

| Theorems | Result |
|---|---|
| `final_period`, `Steady.both`, `nine_dry`, `nine_end` | Exact periodic suffix and both clocks |
| `all_finite`, `all_live`, `startup` | Every full register from the first, with no scheduling input |
| `nine_zero`, `nine_one`, `nine_lowered`, `nine_raised` | Reports across the edits |
| `fast_first`, `fast_quiet`, `slow_first`, `slow_quiet` | Exact first alarm starts at 44b+1 and 44b+8, or permanent silence |
| `earliest`, `shortest`, `no_gain` | Timing and window lower bounds |
| `shared`, `multiplicity`, `no_length` | Infinite-column indistinguishability |
