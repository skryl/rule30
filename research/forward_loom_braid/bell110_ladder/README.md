# Any finite number of samples, and the first false positive

The [Link](../bell110_link/README.md) receiver distinguishes the
two compact Refrain inputs exactly when it takes **two samples**. Adding
one more gives a false positive. On the zero input the queue is already
empty when a literal `11001` reaches sites 8 through 12 at tick 30,213.
The receiver accepts it. Both fixed alarms start for the first time at
tick 31,558.

This is a theorem on ordinary Rule 30 histories. It also identifies a
specific failure of leaving the [East](../bell110_east/README.md)
receiver active forever on those same eastern data.

## What changes with the number of attempts

Fix n ≥ 0. Place n copies of the waiting command 1855 followed by one
copy of the release command 1938. Keep the entire eastern half-line
unchanged. The western control is independent of those data.
For 0 ≤ j ≤ n, the three raw cells at sites 8, 9, 10 at
tick 10,055 + 10,079j match the infinite receiver. A high at 9
selects 8. A low selects 10.

* If the first high result occurs at j, the **first** 19-cell spatial
  alarm and the **first** 13-tick vertical alarm both start at
  10,079(j+1) + 1,321. This includes windows crossing lap boundaries.
* If all n+1 results are low, both alarms stay absent forever.
  If only the final attempt succeeds, it gives exactly one start.
* Increasing n preserves earlier successes. The infinite receiver
  eventually fires exactly when some finite ladder fires.

These statements hold for arbitrary eastern data. Any earlier success
ends the guarantee of further active sampling.

## The compact Refrain source

Only initial site 45 differs. The original queue decoder sees growing
trains of `0110` on input one and an empty tape after one pop on input
zero, on every finite ladder. Those statements use calibrated moving
taps. The alarms use only the fixed local patterns.

| Total samples | First alarm on one | First alarm on zero |
| --- | --- | --- |
| 1 | Never | Never |
| 2 | 21,479 | Never |
| 3 or more | 21,479 | 31,558 |
| Infinite receiver | 21,479 | 31,558 |

The infinite row has the stated alarm times. The clock construction
below certifies unbounded queue semantics for each **finite** ladder.
It does not provide that clock for the infinite receiver.

## Source compatibility

Given a Fast Clock with header period P not divisible by 101, keep its
initial data from any ray r at or below its fixed header. Translate r
to site 0 and put the receiver to the west. All retained rays agree
at every future moving time. The new clock has the same period, age
and program tables, including the Binary table. Each old tap at or
above r retains its translated location. Taps farther west can change.

The western tape eventually equals period-101 stock. One bound on the
start of the finite patch is −10 − 26T with T = 10,079n + 11,084.
A backward step uses a `010` in the next 25 cells to recover the
earlier field. Ladders whose n differ by a multiple of 101 have
identical stock phase. The period-101 field supplies a different
moving ray at every delay P·2ʲ. This remains true if a successful
alarm interrupts the intended control sequence early.

The samples detect a local gate result. A general connection between
that result and a marked tag command remains open. The third sample
shows why repeating the existing gate does not by itself solve this.

## Lean

Import [LadderFamily](../../../Rule30/ForwardLoomBraidBell110LadderFamily.lean)
in namespace `Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder`.

* [Share](../../../Rule30/ForwardLoomBraidBell110LadderShare.lean) and
  [Alarm](../../../Rule30/ForwardLoomBraidBell110LadderAlarm.lean) prove the
  common samples, first times, all-time silence and monotonicity.
* [West](../../../Rule30/ForwardLoomBraidBell110LadderWest.lean),
  [Clock](../../../Rule30/ForwardLoomBraidBell110LadderClock.lean) and
  [Mount](../../../Rule30/ForwardLoomBraidBell110LadderMount.lean) prove the
  fixed background and clock transfer.
* [Probe](../../../Rule30/ForwardLoomBraidBell110LadderProbe.lean) computes
  arbitrary successive apertures up to the first hit.
  [Third](../../../Rule30/ForwardLoomBraidBell110LadderThird.lean) proves
  the false positive. The theorem `exactly` characterizes the
  unique working cutoff for these singleton inputs.

## Raw replay

```sh
make orbit_fast preload_fast
python -m research forward_loom_braid_bell110_ladder 0 --samples 2
python -m research forward_loom_braid_bell110_ladder 0 --samples 3 --check-data
python -m research forward_loom_braid_bell110_ladder 1 --samples 4
python -m research forward_loom_braid_bell110_ladder --east 1001 --samples 5
python -m unittest discover -s tests -p test_forward_loom_braid_bell110_ladder.py
```

Each run compares every five-cell window at sites 8 through 12 with
the same number of samples on the repeated receiver. The printed
windows stop at the first hit. The replay checks all ordinary alarm
starts through the first start or through the last scheduled alarm
date on a miss. Lean supplies the all-time result.
