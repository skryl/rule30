# Three ticks at one stationary cell

Watch **site 0** on an ordinary Rule 30 run from tick zero. Report
when the last three samples are **101**. This single test supports
two different installations.

* On a finite legal [counter program](CLOCK_RAIL_PARITY.md), report
  exactly when the result is at most a preset nonnegative integer z.
  Set z to zero for a zero test.
* On a repeating background with two literal input bits, report
  exactly when at least one bit is low. This is NAND.

The clock produces all four two-bit words. Three samples are the
shortest possible contiguous alarm word for this idle trace.
The eight-tick lower bound in [the other construction](CLOCK_VERTICAL.md)
applies to a different background.

## How to run it

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.grid_revisit.grid_revisit_clock_rail_beat_gate threshold '~E~O' 0 0
python3 -m research.general.grid_revisit.grid_revisit_clock_rail_beat_gate threshold '~E~O' 1 0
python3 -m research.general.grid_revisit.grid_revisit_clock_rail_beat_gate nand 0 1 0
```

On the first two boards, one initial bit changes the result from 0
to 5. The first reports at tick 88,364. The second never reports.
The native runner checks a finite interval. The [Lean
theorem](../../../Rule30/GridRevisitClockRailBeatThreshold.lean)
covers all time.

## What controls the alarm

The [ordinary meter](CLOCK_BEAT.md) reports after a fixed setup time
B plus 60 ticks for every complete pair in its result. To compare q
to z, append a single instruction. Increment if z is even and hold
if z is odd. This puts q and z on the right sides of a pair boundary.
The new setup time B includes this instruction and any padding.
Set the cutoff R to B + 60 floor(z/2) + 4.

```text
initial row          west               site 0                east
... 101010 | closing patch | 60-cell field | coupler | program | a | 000 ...
                         −R

q ≤ z      First 101 is complete by R − 2.
q > z      Idle until R, then high forever.
```

Only sites strictly west of −R change when we add the patch. The
radius-one light cone leaves the observed cell untouched through tick R.
If the clock keeps beating through R, its initial western half-line and
site 0 determine the entire western history up to that tick. This
common history lets us prepare a patch that brings an alternating
background up to site 0 exactly at R. The receiver is already high
on that tick. It stays high forever, with no spurious match across
the join. See the [closure proof](../../../Rule30/GridRevisitClockRailBeatGate.lean).

The detector never reads a timestamp. It does not know the program,
the cutoff or the threshold. The loader knows the program and threshold,
and never evaluates the result. The cutoff still comes from a prescribed
finite script. This does not provide a universal machine with an
autonomous stop signal.

## Two inputs at arbitrary distance

In the [unbroken periodic field](../../../Rule30/GridRevisitClockRailBeatIdle.lean)
both designated inputs are high. Pick any m ≥ 0 and place the inputs
at sites 124 + 60m and 129 + 60m. All other cells keep their background
values. The first word and its [data port](../../../Rule30/GridRevisitClockRailBeatSwitchRun.lean)
are as follows.

| First input | Second input | First 101 starts | Site +4 then |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 368 + 180m | 1 |
| 0 | 1 | 368 + 180m | 0 |
| 1 | 0 | 380 + 180m | 1 |
| 1 | 1 | Never | — |

Forcing the first input low sends the complement of the second bit
to a fixed cell at a time independent of its value. Keeping the
second input high gives a one-cell trigger that can be arbitrarily
far from the receiver. The [launch calculation](../../../Rule30/GridRevisitClockRailBeatSwitch.lean)
verifies three complete pulses with a digit set by the first input
and an end marker set by the second.
