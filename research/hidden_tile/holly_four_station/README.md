# Stationary head feedback and a missed clock pulse

[Trace the first write](https://rule30.computer/#circuits?demo=growth&mode=station4&t=65416) ·
[See it return](https://rule30.computer/#circuits?demo=growth&mode=station4&t=342191) ·
[Compare the stop](https://rule30.computer/#circuits?demo=growth&mode=station4&word=1100&t=140365)

A [four-slot moving queue](../holly_four_ring/README.md) can execute
a head-dependent instruction and return to the same sites every
69,537 Rule 30 ticks. With one repeating command and one pair of
periodic exteriors, changing just the initial queue can select between
two outcomes.

| Initial queue | First turns, oldest bit first | Clock at site −850 |
| --- | --- | --- |
| 0100 | 0100 → 1001 → 0010 → 0100 → … | Repeats every 69,537 ticks forever |
| 1100 | 1100 → 1000 → 0000 → 0000 → … | First missing high at tick 140,365 |

All ticks of the two clock traces agree except for one high lost on
each 0000 turn. Both runs are ordinary unedited Rule 30 orbits.

**Capacity limit.** The stationary return stores three bits. It accepts
eight possible four-slot words. Five can occur after one instruction.
The moving queue by itself admits all sixteen, but the stationary
return cannot distinguish all sixteen. The alarm means the word 0000
has been reached. It does not establish that a cyclic tag queue of
arbitrary length has run out of data.

## What the head computes

Let the four slots be a b c d. Every turn shifts b c d forward. If
b c d is 100 then N appends the complement of the departing head a
and C appends a. In every other case both instructions append the
majority of b c d. The instructions come from the initial western
program. The head and waiting bits come from the current physical
packet.

| Word | Next under N | Next under C |
| --- | --- | --- |
| 0100 | 1001 | 1000 |
| 0010 | 0100 | 0100 |
| 1000 | 0000 | 0000 |
| 1001 | 0010 | 0010 |
| 0000 | 0000 | 0000 |
| 1100 | 1000 | 1001 |
| 0001 | 0010 | 0010 |
| 1010 | 0100 | 0100 |

The new bit becomes the head four turns after its admission. In the
0100 cycle the 1 written on the first turn becomes the head on turn
four, counting from zero. The same physical sites are used on every
iteration. The data travel between sites inside each turn.

## Where to look

Add 69,537 times the turn number to each time below. A complemented
observation reads physical 0 as logical 1 and vice versa.

| Signal | Site | Tick | Polarity |
| --- | --- | --- | --- |
| Oscillator pulse | −850 | 1,291 | High unless the word is 0000 |
| Head contact when b c d = 100 | 2,571 | 64,012 | Direct |
| Head a | 2,560 | 64,043 | Direct |
| Second b | 2,547 | 64,049 | Complemented |
| Third c | 2,556 | 64,023 | Direct |
| Last d | 2,566 | 64,012 | Complemented |
| N admission | 1,918 | 65,416 | Complemented |
| C admission | 1,966 | 65,312 | Complemented |

There are also two fixed alarms that need no knowledge of the turn
phase. A horizontal word of 18,447 cells beginning at site −18,929
and a vertical word of 18,080 ticks at site −850 both start exactly
at tick 965 of each 0000 turn. Their first start on input 1100 with
repeated N is 140,039. Lean excludes all other start times.

## Two ways to change the outcome

* **Preloaded control.** Starting at 0100, copy the head on turn
  3m and use N elsewhere. The first 0000 occurs on turn 3m + 2.
  The control selects the delay before the run. The proof gives fixed
  periodic exteriors per such program, which may depend on m.
* **One-cell diagnostic.** Keep the original all-N program and
  initial 0100. Invert the cell at site 2,571 at tick 64,012 of
  turn 3m. The same delayed alarm follows. The clock differs from
  its unedited counterpart exactly on the pulse ticks starting on
  turn 3m + 2. For m = 0 its entire trace equals the ordinary 1100
  trace. This intervention checks the causal effect of a physical bit.
  No edit is required in either ordinary run in the first table.

## Check the result

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_four_station 0100 NNNN --scan
python -m research hidden_tile_holly_four_station 1100 NNNN --scan
python -m research hidden_tile_holly_four_station 0100 NNNN --scan --flip 0
python -m research hidden_tile_holly_four_station 0100 CNN --scan
python -m unittest discover -s tests -p test_hidden_tile_holly_four_station.py
```

The replay reconstructs a finite western prefix and evolves a single
Rule 30 cone using the fastest available backend. The tests compare
all 278,148 sensor samples of the four-turn runs. Only ticks 140,365
and 209,902 differ between the live and stopped inputs. Separate tests
exercise all eight words and both commands with and without the edit
through the conversion and return stages.

## Lean proof map

* [In](../../../Rule30/HiddenTileHollyFourStationIn.lean) and
  [Out](../../../Rule30/HiddenTileHollyFourStationOut.lean) verify the packet
  conversions by finite traces.
* [Turn](../../../Rule30/HiddenTileHollyFourStationTurn.lean) and
  [Run](../../../Rule30/HiddenTileHollyFourStationRun.lean) compose conversion,
  admission, return and repeated operation on one orbit.
* [Period](../../../Rule30/HiddenTileHollyFourStationPeriod.lean) supplies
  common periodic exteriors for all eight inputs to each eventually
  periodic program.
* [Alarm](../../../Rule30/HiddenTileHollyFourStationAlarm.lean) and
  [Clock](../../../Rule30/HiddenTileHollyFourStationClock.lean) prove the
  detector equivalences and the all-tick oscillator comparison.
* [Slots](../../../Rule30/HiddenTileHollyFourStationSlots.lean) proves the
  physical measurements, head interaction, shift and reread.
* [Cycle](../../../Rule30/HiddenTileHollyFourStationCycle.lean),
  [Edit](../../../Rule30/HiddenTileHollyFourStationEdit.lean) and
  [Example](../../../Rule30/HiddenTileHollyFourStationExample.lean) prove the
  examples, including the exact change in the oscillator and both
  detector equivalences for windows spanning the intervention.
