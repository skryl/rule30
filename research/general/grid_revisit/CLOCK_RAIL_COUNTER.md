# A live zero test starts the next computation

A Rule 30 pulse train holds a nonnegative integer. Eleven additional
rays can read **whether that integer is zero**, discard the train and
write a new marker. The new marker selects the gain of the next
arithmetic record. Multiple later records can reuse the same marker.
This supports arbitrarily many tests in a finite program. A last
computed marker triggers or suppresses a stationary alarm.

## Replay

```sh
make orbit_fast hidden_tile_pin
python -m research.general.grid_revisit.grid_revisit_clock_rail_restart '1?!' 0
python -m research.general.grid_revisit.grid_revisit_clock_rail_restart '1?!' 1
python -m research.general.grid_revisit.grid_revisit_clock_rail_restart '1?!' 0 --flip 0
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_clock_rail*.py'
```

The initial count is zero. Just one cell selects the initial marker.
The same compiled program, closing patch, checkerboard on the west
and blank exterior on the east work with either input.

| Instruction | New count | New marker |
|---|---|---|
| `+` | count + 1 | 1 |
| `-` | count − 1, requires a positive count | 0 |
| `.` | unchanged | 0 |
| `?` | 1 if the count was positive, otherwise 0 | same as new count |
| `!` | 1 if the count was zero, otherwise 0 | 1 if the old count was positive |
| `1` | add the current marker | unchanged |
| `0` | add the complement of the current marker | unchanged |

The program `1?!` copies the initial marker into the counter, tests
positivity, then tests the resulting count for zero. A further test
at the terminal chooses the speed of the outgoing front. The alarm
reports exactly when the final count is zero.

| Initial bit | First test | Second test | Terminal test | Stationary report |
|---|---|---|---|---|
| 0 | 0 | 0 | 1 | never |
| 1 | 1 | 1 | 0 | tick 247009 |

Each test writes the old **nonzero** predicate on two adjacent cells.
The replay can change a single copy of the first one, immediately
after observing it. That experiment flips both subsequent readings
and reverses the alarm answer. This intervention is a replay diagnostic.
The Lean alarm theorem is for the ordinary unedited orbit.

In contrast with a fixed-width register, the count entering a test
can be arbitrarily large. For example, after any legal prefix, `?111`
sets the count to four if it was positive and zero otherwise. With
`k` occurrences of `1` this produces any requested gain of `k+1`.
The growing instruction stream remains preloaded. The restart destroys
the old count. Storing it through a conditional operation and growing
new instructions during execution remain open.

## The physical branch

At tick `t`, ray `n` denotes site `s+t−n` for a translated origin
`s`. At a command boundary the [Guard counter](../../bobbin/relay/TWIN_GUARD.md)
encodes a count `i` as `i` copies of a 15-tick pulse followed by a
marker. A trit is 2 when ray `n−1` is high, 1 when only `n−2` is
high and 0 otherwise. The following trit strings are chronological.

| Incoming at ray n | Condition | Outgoing at ray n+11 |
|---|---|---|
| `212012121212020` | at least one pulse | `012201212` |
| `012200212` | empty, marker low | `012200212` |
| `012201212` | empty, marker high | `012200212` |

The literal word is `0xc8` over eleven rays, least significant bit
first. Its first two cells become two copies of the nonzero test one
tick later. Its outgoing marker is immediate and the four preceding
trits agree with the normal pulse history. The following 713-ray
[MINUS or PLUS record](../../bobbin/relay/TWIN_RACE.md) adds 33 or
34 periods according to this marker. At 495 ticks after the test,
33 periods have been spent and the live counter holds zero or one.
A script can continue with any legal sequence of ordinary arithmetic,
further tests or fresh charges. The proof makes no assumption about
the unconsumed continuation beyond its program encoding.

## Two stationary tests

The detector searches a 557-cell word at every tick and every one of
218 fixed neighboring placements between sites −773 and 0. A prewound
closing patch restores a permanent checkerboard when the slow front
fails to arrive before closure. The patch is independent of all
intermediate results and of the input bit. Simulations scan through the
end of closure. The Lean theorem excludes later false positives too.

The earlier version attaches directly to an ordinary Guard program.
For a threshold `z` it repeats each command 53 times and uses the same
detector, with a patch chosen by program length and threshold. It
accepts exactly the legal runs whose final count is at most `z`, unless
an inhibit bit is set. The restart version above needs no repetition.

```sh
python -m research.general.grid_revisit.grid_revisit_clock_rail_counter '+' --threshold 0
python -m research.general.grid_revisit.grid_revisit_clock_rail_counter '.' --threshold 0
```

## Lean certificates

* [CapGate](../../../Rule30/GridRevisitClockRailCapGate.lean) proves early arrival
  and permanent silence for sufficiently late arrivals.
* [CounterTest](../../../Rule30/GridRevisitClockRailCounterTest.lean)
  gives the all-time counter threshold theorem.
* [Restart](../../../Rule30/GridRevisitClockRailCounterRestart.lean)
  proves the eleven-cell test, both live copies and the next arithmetic step.
* [Script](../../../Rule30/GridRevisitClockRailCounterRestartScript.lean)
  proves arbitrary finite composition and amplification.
* [Sync](../../../Rule30/GridRevisitClockRailCounterRestartSync.lean)
  bounds the receiver preparation distance at one 713-cell word per
  120 ticks of prehistory.
* [Input](../../../Rule30/GridRevisitClockRailCounterRestartInput.lean)
  and [Alarm](../../../Rule30/GridRevisitClockRailCounterRestartAlarm.lean)
  give `Restart.alarm`, `Restart.same` and `Restart.copies` on the actual row.
