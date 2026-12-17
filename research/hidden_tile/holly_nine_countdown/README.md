# A nine-state countdown with a stationary alarm

The fixed program `54641` makes site **−869** an oscillator for one
input and a countdown indicator for eight others. The entire sensor
trace repeats every **61,435 ticks** on input 8. For any input d from
0 through 7, its trace agrees with that oscillator until tick

```text
61,435 × d + 1,438.
```

At this tick the reference high is missing. It is missing again once
per round forever. Every other tick still agrees. Lean proves these
statements for arbitrarily many rounds, using a common program and
common periodic exteriors. The initial phase alone selects the input.

The effect is physical. Neither the program nor a decoder has to
recognize a register value and then write the alarm bit. A fixed
local word also recognizes every alarm with no knowledge of the
round number. This is a finite countdown. It does not prove that
an unbounded tag computation can produce such a signal.

## Where the signal comes from

The [nine-phase register](../holly_nine_return/README.md) visits
the same eleven sites every 12,287 ticks. Each visit includes a
transmitter which may move west by up to five elementary commands
before the launch. The sensor is placed by the farthest launch.

* With fewer than five preliminary commands, the entire signal
  stays east of the sensor.
* With five, the transmitter is centered at −784 on tick 952.
  The sensor sits 85 sites farther west. Only launch phase zero
  touches it, suppressing a single high 486 ticks later.

Instruction 5 uses five spins, so incoming phase 4 becomes launch
phase zero. The other four instructions in `54641` keep the sensor
clear. On each complete round the following encoding gives a
saturating decrement, with code 8 held separately.

| Code | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Register phase | 4 | 2 | 6 | 5 | 7 | 3 | 1 | 0 | 8 |
| Code next round | 0 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 |

## Recognition at arbitrary times

A 4,096-tick word at site −869 recognizes the marked launch. Its
first symbol occurs 486 ticks before the missing high. An equivalent
4,580-cell spatial word extends from site −4,964 through −385 at the
same start time. Both tests work at **every integer tick**. They
first match at tick 61,435 × d + 952 for the finite inputs and
never match on input 8.

The proof excludes accidental matches in two ways. A candidate in
the controlled interval must contain a low followed 101 ticks later
by a high. In that interval, this can occur only at the isolated
defect. A candidate in the remaining gap would have to contain a
known stretch of ten zeros, which cannot occur in the word.

* [Beat](../../../Rule30/HiddenTileHollyNineBeat.lean) locates the one
  excursion and proves the region west of it stays clear.
* [Signal](../../../Rule30/HiddenTileHollyNineSignal.lean) proves the sensor
  timing and the common blank interval for every instruction.
* [Sync](../../../Rule30/HiddenTileHollyNineSync.lean) proves the temporal
  word recognizes exactly the marked launches.
* [Echo](../../../Rule30/HiddenTileHollyNineEcho.lean) handles **all ticks**
  between the controlled intervals.
* [Detector](../../../Rule30/HiddenTileHollyNineDetector.lean) certifies
  the spatial word with the same recognition times.
* [Countdown](../../../Rule30/HiddenTileHollyNineCountdown.lean) proves
  the common encoding, the round update and the exact trace. See
  `live.oscillates`, `live.first`, `live.loss` and `live.detection`.

## Replay

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_nine_countdown 1 --rounds 2
python -m research hidden_tile_holly_nine_countdown 8 --rounds 2
python -m unittest discover -s tests -p test_hidden_tile_holly_nine_countdown.py
```

The [replay](hidden_tile_holly_nine_countdown.py) evolves one initial
row without edits and checks the entire column at every tick. Input
1 gives one high at tick 1,438 followed by a missing high at tick
62,873. Input 8 preserves both highs. The tests compare all 122,870
ticks in the first two rounds.
