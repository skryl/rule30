# A first empty tape and a stationary alarm at the same tick

Use the cyclic tag program **(0, 1, 01)** on the four inputs **ab1**.
Every command deletes the head and appends the current phase's word
only when the deleted symbol was 1. The phase advances modulo three.
An empty tape stops the program.

Three inputs enter a loop. On the fourth, the first empty tape is
command index 11, displayed at tick 21. That is also the first time
a stationary observer sees **1001 at site −3**, one bit per tick.
The alarm needs only the four most recent readings at that site.
It needs no phase, tick count, tape decoding or simulation of the
source program.

This is a **bounded family**. The four inputs have at most four
symbols in flight. The three continuing inputs share one eventual
cycle. A spontaneous late arrival from an unbounded computation
remains open. Changes made during the comparison tests below are
external diagnostic edits.

## Physical layout and ordinary runs

Use exactly the [two-slot installation](../meter_thirteen_two/README.md).
Sites through 0 carry the phase-11 Canal field. Place
`0x56c56 | (a << 5) | (b << 9)` at sites +1 through +19 with
the low bit first. The initial symbols a, b, 1 occupy +6, +10, +11.
The region from +20 eastward is arbitrary. No further inputs are
required. Here the observed source property is emptiness itself.
The earlier four-phase program on these same rows used a marked
command, and all four inputs eventually emptied in that program.

| Input | Commands 0 through 7 | Commands 8, 9, 10, 11 | First 1001 at −3 |
| --- | --- | --- | --- |
| 001 | 001 → 01 → 1 → 01 → 1 → 1 → 01 → 1 | 1 → 01 → 1 → 1 | Never |
| 101 | 101 → 010 → 10 → 001 → 01 → 1 → 01 → 1 | 1 → 01 → 1 → 1 | Never |
| 011 | 011 → 11 → 11 → 101 → 010 → 10 → 001 → 01 | 1 → 01 → 1 → 1 | Never |
| 111 | 111 → 110 → 101 → 0101 → 101 → 011 → 11 → 10 | 01 → 1 → 0 → ε | Tick 21 |

Command index 0 denotes the initial state. Commands 0 through 7 are
displayed at ticks 0 through 7. The [initial tape display](../../../Rule30/WatchHeadCanalMeterThirteenCycleRead.lean)
uses an ordered sequence of slots, some optional. Each occupancy and
payload comes from a fixed cell or its complement for that command.
For example, at tick 1 the first two symbols are +9 and +8.
If +7 is low, append +6 to that display. At tick 2, display +3,
then +9 if +6 is high, then +4 if +10 is low. These last two
possible entries are the generated 0 and 1.

The remaining display repeats every 13 ticks. With lap j starting
at zero and d equal to 8 + 13j, the schedule is fixed across all inputs.

| Command index | Tick | Phase | Local display | Continuing | Terminal |
| --- | --- | --- | --- | --- | --- |
| 8 + 3j | d | 2 | Empty if −3 is high. Otherwise 1 if +6 is high, else 01 | 1 | 01 |
| 9 + 3j | d + 5 | 0 | 1 if +1 is high, else 01 | 01 | 1 |
| 10 + 3j | d + 12 | 1 | The bit at −2 | 1 | 0 |
| 11 + 3j | d + 13 | 2 | Same display as the next lap's first row | 1 | ε |

On a continuing run the rhythm at −3 is `1010110001101` repeated
forever. It excludes 1001 even across lap boundaries. On input 111
the rhythm agrees up to and including tick 20. At tick 20 the cells
at −4, −3, −2 read 100. Rule 30 therefore raises −3 at tick 21
in place of the expected low. This is the first 1001.

## What changes the outcome?

* Assign the first pair of indicators at tick 1, at +7 and +9.
  The ordinary dynamics rewrites them at +6 and +10 at tick 2.
  The display from command 1 onward follows the substituted input.
* A second assignment can independently change the generated slots
  at tick 2. All **64** combinations of original input, first pair
  and final pair have an alarm exactly when the final pair is 11.
  The [diagnostic slot display](../../../Rule30/WatchHeadCanalMeterThirteenCycleSlots.lean)
  tracks every command even after this second substitution. For
  commands 4–6 it combines two literals in one occupancy check per
  row. Its other checks are single literals. Both displays agree on
  every ordinary run.
* On a fresh copy of any continuing history, choose any lap j.
  Changing just +6 to low at d, +1 to high at d + 5, or −2 to low
  at d + 12 forces the corresponding terminal suffix. Each single
  edit produces the first 1001 at d + 13. No intervening edits
  are needed. Conversely, setting only +6 high at tick 8 on the
  ordinary 111 history suppresses the alarm forever.

The interventions show continuing sensitivity to a single change
at any lap. They do not generate the time of that change. In this
family the only unedited positive makes the decision on the first lap.

## Replay and proofs

```sh
python -m research watch_head_canal_meter_thirteen_cycle
python -m research watch_head_canal_meter_thirteen_cycle --data 00 --first 10 --writes 11
python -m research watch_head_canal_meter_thirteen_cycle --data 10 --stop 1000 --site 6
python -m unittest discover -s tests -p test_watch_head_canal_meter_thirteen_cycle.py
lake build Rule30.WatchHeadCanalMeterThirteenCycleSlots
```

The [runner](watch_head_canal_meter_thirteen_cycle.py) reads raw Rule 30
rows. It checks the separately computed tag trace only after sampling.
[Clock](../../../Rule30/WatchHeadCanalMeterThirteenCycleClock.lean) proves the
strictly increasing command schedule. [Live](../../../Rule30/WatchHeadCanalMeterThirteenCycleLive.lean)
proves the continuing case by induction, with no finite sampling
cutoff. [Alarm](../../../Rule30/WatchHeadCanalMeterThirteenCycleAlarm.lean)
and [Stop](../../../Rule30/WatchHeadCanalMeterThirteenCycleStop.lean) prove
the terminal chain. [Trial](../../../Rule30/WatchHeadCanalMeterThirteenCycleTrial.lean)
proves the single-cell diagnostics. [Result](../../../Rule30/WatchHeadCanalMeterThirteenCycleResult.lean)
states the complete ordinary correspondence and equivalence between
source halting and the existence of the physical alarm.
