# A computed speed drives a fixed detector

A pair of neighboring cells in a periodic Rule 30 field has three
possible effects. The pair can leave the field untouched, launch a
front at one speed or launch it at another. The same 557 cells at
sites −556 through 0 give the report in every case.

Choose any positive scale `k`, let `A = 44254k`, and place the two
input bits at `A+20` and `A+21`. All other cells follow the same
713-cell period for this scale. At tick 27 the ordinary cell at
`A+18` contains their AND.

| Inputs | AND | First detector report | Tick when k = 1 |
|---|---:|---|---:|
| 00 | 0 | Never | — |
| 01 or 10 | 0 | `42+100485k` | 100527 |
| 11 | 1 | `42+111180k` | 111222 |

The AND controls the date. On each active input, changing **just**
that cell at tick 27 swaps the first two possible arrival dates,
a change of 10,695 ticks per unit of scale. This intervention is a
diagnostic. The ordinary runs require only the two initial input bits.

## How the signal travels

The field uses the MINUS record of the [two-speed
race](../../bobbin/relay/TWIN_RACE.md). Its idle waveform repeats
every 15 ticks in the moving coordinates. At tick 42 an active input
releases one of two pulse markers at physical site A. The marker
travels 713 rays per record. A ray moves east by one site per tick,
so 495 ticks per record advances 218 physical sites west. The other
speed takes 510 ticks and advances 203 sites west. The distance
`44254k` is `218 × 203 × k`.

The detector expects a low front followed to its west by 556 idle cells.
A 20-bit segment of those cells identifies a unique phase and place in
the entire idle field. On the final approach this segment excludes
every earlier match. The full 557 cells are compared without a clock.

This is a stationary reachability result with a runtime choice of
arrival date. The no-report branch in this example is an untouched
periodic field. Triggering or suppressing arrival from a persistent,
unbounded computation is a separate step. Universality remains open.

## Replay

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_clock_rail 1 0
python -m research.general.grid_revisit.grid_revisit_clock_rail 1 0 --flip
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_clock_rail.py'
```

The accelerated replay checks a necessary 32-bit suffix at every tick
and verifies the entire word at a candidate hit. It uses a finite
observation horizon. The no-report proof covers all times.

## Lean

* [ClockRail](../../../Rule30/GridRevisitClockRail.lean) and
  [Anchor](../../../Rule30/GridRevisitClockRailAnchor.lean) establish
  the approaching idle region and the unique 20-bit segment.
* [Pass](../../../Rule30/GridRevisitClockRailPass.lean),
  [Field](../../../Rule30/GridRevisitClockRailField.lean) and
  [Watch](../../../Rule30/GridRevisitClockRailWatch.lean) give
  the first stationary report for an aligned incoming count on
  the carrier and the silence of the unaltered field.
* [Trigger](../../../Rule30/GridRevisitClockRailTrigger.lean),
  [Input](../../../Rule30/GridRevisitClockRailInput.lean) and
  [Alarm](../../../Rule30/GridRevisitClockRailAlarm.lean) prove the
  two input cells, computed AND and causal change of the first date.
