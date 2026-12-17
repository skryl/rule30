# A generated exclusive-or bit controls a stationary alarm

An ordinary cyclic tag computation writes a bit x, reads it again
after an unbounded delay and appends the new bit `b = x XOR y`.
A later read of that appendant chooses between exhaustion and an
infinite sequence of rewrites. The same bit occurs at **site 0**
of an unedited Rule 30 orbit. Eight ticks later **10011 at sites
5 through 9** reports exactly the emptying branch. The alarm is
a simultaneous spatial test applied on every row, including row
zero. Its negative cases are silent forever.

The two inputs are separate. At a fixed length the encoder
prepares one western field from x. The sole dependence on y
is one additional cell. Flipping that cell alone exchanges the
halting and nonhalting runs. A different diagnostic, flipping
the generated bit at site 0, reverses the scheduled spatial
test and every subsequent raw loop contact.

## Source table

Use `T(0)=1000`, `T(1)=0100` and `U(i)=T(i) 0^14`.
The [eighteen appendants](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarrySource.lean)
are

| Phase | Appendant | Phase | Appendant | Phase | Appendant |
| --- | --- | --- | --- | --- | --- |
| 0 | 0000 | 6 | T(1) | 12 | U(0) |
| 1 | 000000 | 7 | T(0) | 13 | U(1) |
| 2 | T(0) | 8 | U(0) | 14 | U(1) |
| 3 | T(1) | 9 | ε | 15 | U(0) |
| 4 | T(0) | 10 | U(1) | 16 | ε |
| 5 | T(1) | 11 | ε | 17 | ε |

Start at phase zero with `!y y !x x` followed by zeros to a
total length `I = 144(n+1)`, for any nonnegative n. Positions
and commands are numbered from zero.

1. The first pair appends four or six zeros. The second appends
   T(x). The newly written x is at appendant index 1.
2. After the initial I pops and the generated `4+2y` zeros,
   the T(x) letter begins at phase `4+2y`. Its high selects
   T(b) at command `I+4+2y+x`. The changing phase computes b.
3. At command `I+9+2y`, appendant index 1 of T(b) is at the head.
   A high in that slot appends nothing. A high in the preceding
   slot instead appends U(y).
4. For `b=1` the queue first empties after `I+12+2y` pops.
   For `b=0` the next letter is U(y). Each U(v) appends
   U(v XOR y) in another eighteen ordinary commands.

[`generated`, `exhausted` and `lineage`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryMachine.lean)
track the selected high, the actual appended positions, the
time to the head and the first empty queue. For y=x=1, the
later bits alternate forever. For y=x=0 they stay zero.

## The wave and its guard

Let `X = −I−6`. The four rightmost seed cells, west to east,
are `!x 0 !y 1` and all cells to the east start blank. Every
two Rule 30 steps these four cells move two places east with
the same form and with x replaced by `x XOR y`. Every four
steps they return to the original form in this frame.
[`packet.xor`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryWave.lean)
works for arbitrary values to the west.

| Site | First four samples from the indicated tick | Start tick |
| --- | --- | --- |
| X | 1 y 0 x | 0 |
| −6 | 1 y 0 x | I |
| 0 | 1 y 0 b | I+6 |
| 8 | 1 y 0 b | I+14 |

In particular, the incoming x at site −6 on tick I+3 precedes
the ordinary T(x) writer. The bit at site 0 on tick I+9 is b.
[`generated_test`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryLink.lean)
identifies its original writer and the later rule selected by
its appendant. For every surviving rewrite the current bit
is at site `6+18k` and tick `I+15+18k`. The moving contacts
are separate from the stationary alarm.

The spatial alarm requires a guard to exclude later coincidences.
The [western preparation](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryProfile.lean)
uses the [Flare inverse](../../../Rule30/CompassQueueFlareBack.lean) with
blank right boundary. For each x it pulls back a protected row
from `I+17`. This row has the period-143 exterior to the west
of site 4 and word 163 or 227 at sites 4 through 12, packed
least significant bit first. Both words satisfy phase ten of
the [Cancel invariant](../../../Rule30/CompassGrowthCounterRaceCancel.lean).
Every allowed phase excludes 10011 at sites 5 through 9.

The [encoder](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryCode.lean)
sets site X−1 to !y after that preparation. No other cell
uses y. The western field depends on x and the length, and
its construction fixes the guard date. It never needs the
joint input or the queue trajectory. The two possible fields
have the same left period and phase, the same right period,
and the same patch interval. The full seven-bit check is small.

| yx | Seed at X−6 through X | At 5 through 11 on tick I+17 | Alarm |
| --- | --- | --- | --- |
| 00 | 0111011 | 1000101 | Silent forever |
| 01 | 1000011 | 1001101 | Fires |
| 10 | 0111001 | 1001111 | Fires |
| 11 | 1000001 | 1000111 | Silent forever |

Those seven bits return after sixteen ticks in the moving frame.
Since `I+17 ≡ 1 mod 16`, one update determines the table. For
x=y the replacement leaves the prepared field unchanged, so
the full protected row is present and the invariant applies.
On either branch the four rightmost cells already prohibit an
earlier firing. Until tick I+14 at least one of sites 8 and 9
is blank. On tick I+15 site 7 is high. On I+16 site 8 is low.

[`Wall.simulation` and `Wall.realizes`](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarrySimulation.lean)
use the repository's ordinary Simulation and Detector definitions.
One source step advances the orbit by one tick. The relation is
indexed by elapsed time on these inputs. At exhaustion the alarm
follows after three or five ticks. The spatial test needs neither a
moving cursor nor a clock input.

## Causal tests

The [intervention proofs](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryCut.lean)
separate three claims.

* Changing site X−1 on row zero produces the exact opposite
  y input. The equivalence covers all future time.
* Changing site −7 at tick I flips the arriving control, preserves
  the incoming x, and reverses the generated b and the spatial
  test at I+17.
* Changing site 0 at tick I+9 flips the generated b itself. On
  the resulting ordinary continuation there is no detector hit
  for the next eight samples starting with the edited row. The
  detector at I+17 is reversed. All later raw loop samples are
  reversed as well.

The two late edits test the designated decision. They can disturb
the western guard, so permanent silence after such an edit is not
claimed. All normal simulations use unedited trajectories.

## Scope and replay

With just four seed sites on blank tails the same raw calculation
works for every positive multiple of 36. A [five-state alarm](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoCarryAlarm.lean)
at site 0 reads the third sample after the first high and then
retires. The spatial theorem uses the stronger guard construction
above and the narrower length family.

The information content is two independent bits plus an arbitrary
initial delay. The exceptional test occurs once. Later generated
bits continue changing on a live branch, with no return to the
halt test on that branch. General queue storage and repeated
data-dependent decisions remain open.

The replay tests the spatial alarm on every tick. Separately it
checks the optional head observer against an annotated FIFO. That
observer uses the leading data cells, stationary sites −6 and 0,
and one east-moving probe launched at the first high on site −6.
The Lean results identify each writer and its raw contact. The
complete streaming observer is checked in Python.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryCut
python3 -m research compass_growth_counter_race_pair_tag_shift_echo_carry 0 11 --interrupt
python3 -m research compass_growth_counter_race_pair_tag_shift_echo_carry 1 10
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_echo_carry.py'
```

For n=0, the 01 and 10 inputs first empty after 156 and 158
commands respectively. Both first fire on tick 161. On input
11 the ordinary run is silent. Changing the generated bit at
site 0 on tick 153 makes the detector read 10011 on tick 161.
