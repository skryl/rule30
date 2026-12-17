# A pulse selects a stored bit and drives a fixed alarm

Rule 30 can use a pulse to select between a stored bit and a bit
carried by a delay. It can also compare a count with a **known lower
bound**, run a finite chain of gates on the comparison, and report a
low result with the fixed word `01010100` at ordinary sites −7 through
0. The word alone suffices. The detector needs no counter, history or
time input.

The gate list and a delivery time are prepared in advance. The row
does not adjust the list or choose a later appointment. This leaves
unbounded memory and unscheduled halting open.

## What changes in the row

A [program of literal tests and turns](../../forward_loom/weave/README.md)
starts with a bit in one cell. A test scores a point if its literal
equals the current bit. A turn flips the current bit. Each point
delays a physical pulse by 34 ticks. The installer needs the script
and a threshold `k`. It never evaluates the tests against the chosen
input bit.

For the script `1`, threshold zero, and no subsequent gates, the two
seeds differ only at site 99,185. The right background is zero. The
left background is alternating with the even sites high.

| Initial bit | Score | Four cells at handoff, tick 8,052 | First alarm |
| --- | --- | --- | --- |
| 0 | 0 | `1001` | Never |
| 1 | 1 | `0001` | 217,716 |
| 0, then flip the generated operand | 0 | `0001` after the edit | 217,716 |

Only the last row is a diagnostic intervention. The other two are
ordinary Rule 30 evolutions. The code checks all ticks of this
example, with an optional extra interval. The all-time result is
proved in Lean.

## How the signal gets there

1. **Storage.** The 392-cell finite segment from the last
   [clock path](../clock_passage/paths.txt) has period 68 in the
   frame of rays `r = site − time`. Its input has period 34. The
   two internal phases separated by 34 have identical effects on
   the next two rays to the west. Ray 163 distinguishes the phases.
2. **Selection.** A low pulse selects the delay bit. A high pulse
   selects the stored phase. The result toggles a physical target
   after 307 ticks. [Two consecutive gates](../../../Rule30/ClockSelectorRelay.lean)
   show a generated bit entering another local update. The proof
   checks four small sets of possible prefixes per tick against
   every extension by the next two unknown cells.
3. **Comparison.** A final reset and turn align a high pulse for
   the nominal score `k`. On equality the pulse releases a change.
   A larger score keeps the port quiet for at least 34 more ticks.
   Six rays and seven ticks suffice to make the two patterns in the
   table. The lower program has been installed using the common
   quiet port. Every [gate](../../forward/overview/README.md) takes
   312 ticks and consumes a 456-cell packet.
4. **Observation.** Suppose the last gate ends at tick `n`. Another
   `n/12 + 1` identity packets transport the result. Before delivery
   the stationary observation is in the untouched background or
   crosses the final packet. Neither admits the marker. At delivery
   the lower seven sites are already alternating. A low completes
   the marker. A high fixes the alternating half-line forever,
   independent of the remaining computation to the east.

The inverse prepared regions are triangular. For a specified pair
at the higher boundary, predecessor bits can be solved from high
to low using `left = output XOR (center OR right)`. The two inverse
passes use prescribed clocks, common to both inputs. Synchronization
bounds show that each pass changes a finite region.

## Verification

- [Selection](../../../Rule30/ClockSelectorProgram.lean) and
  [finite placement](../../../Rule30/ClockSelectorFinite.lean)
  handle arbitrary scripts, upper continuations where specified,
  and the fixed one-cell input.
- [Synchronization](../../../Rule30/ClockAlarmDistance.lean) uses
  48 synchronizing words in 456 cells. The protected region retreats
  by at most `10t + 2` cells in `t` inverse steps.
- [The last crossing](../../../Rule30/ClockAlarmGate.lean) checks
  312 individual observations for both operands.
- [The station](../../../Rule30/ClockAlarmStation.lean) and
  [program](../../../Rule30/ClockAlarmProgram.lean) prove the first
  alarm and perpetual silence implications for every gate list.
  [The result](../../../Rule30/ClockAlarmResult.lean) gives the
  backgrounds and the single changed site. The empty gate list at
  `k = 0` reports a positive score with no input promise.

From the repository root, run

~~~sh
lake build Rule30.ClockSelectorRelay Rule30.ClockAlarmResult
python -m research.general.clock_selector.certificates
python -m research.general.clock_selector.clock_selector 1 --after 16
CLOCK_SELECTOR_FULL=1 python -m unittest tests.python.general.test_clock_selector
~~~

The replay stores the exact part of the initial row needed for the
requested observations. The window is fixed in ordinary coordinates.
Bit zero of the packed integer moves one site right per tick, so the
implementation subtracts the tick from the array index. No generated
score or command trace is passed to the detector.
