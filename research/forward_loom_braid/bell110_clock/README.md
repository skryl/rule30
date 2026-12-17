# Two short, stationary alarms for Bell110 Dock

Every ordinary Rule 30 tick can be checked with either of these literal tests.
Both are proved in [Lean](../../../Rule30/ForwardLoomBraidBell110DockLiteral.lean).

| Test | Where to read | Exact word |
|---|---|---|
| One column | Site −878, for 13 ticks starting at t | `0111101010000` in time order |
| One row | Sites −890 through −872 at t | `1000011110110011101` from west to east |

The tests agree at every start time. On [Bell110 Dock](../bell110_dock/README.md)
with **D = 1**, neither ever fires. With **D = 0**, both fire exactly at
**1321 + 69,936 k** for k = 0, 1, 2, …. The period describes the result.
The tests themselves need no counter, phase check or reference trace.

The two initial rows can differ at just site −1. Their western program is
identical and ultimately periodic, and everything at sites 0 and higher may
be arbitrary. The D bit circulates through an actual Rule 30 feedback loop.
A source of halt events from an unbounded queue is still needed.

## Where the pulse comes from

Site −878 carries a repeating clock. With D = 1 the clock is intact.
With D = 0 a single high is missing at tick **1331 + 69,936 k**.
Every other sample is identical, including the first pass and each return.
The polarity at −878 is opposite to that of the six-tick read at −6.

[Echo](../../../Rule30/ForwardLoomBraidBell110DockEcho.lean) extends the Holly clock
argument to this flight. The receiver sends D = 0 to Holly value 4 and D = 1
to value 7. Only value 4 removes a high from the passing clock.
[Clock](../../../Rule30/ForwardLoomBraidBell110DockClock.lean) accounts for the full
trace. The two ordinary runs need no edits. In a separate
[diagnostic experiment](../../../Rule30/ForwardLoomBraidBell110DockBreak.lean), changing
D from 1 to 0 at a later contact leaves every sample before the first new
missing high unchanged. The vertical word then starts ten ticks before
each new missing high. This includes checks spanning the edited contact.

## Excluding false alarms

[Word](../../../Rule30/ForwardLoomBraidBell110DockWord.lean) checks the thirteen possible
starts whose windows include the missing high. Exactly one matches. All other
windows are also present in the unbroken reference cycle, so it suffices to
show that the word never occurs in that cycle.

* In the long periodic part of the flight, all 101 phases are checked.
* For the landing, return and launch, a [finite strip](../../../Rule30/ForwardLoomBraidBell110DockData.lean)
  covers 17,545 consecutive samples. It includes twelve extra ticks at each
  end for windows that cross the boundaries.
  The [edge proof](../../../Rule30/ForwardLoomBraidBell110DockFence.lean) uses the final
  strip and two known eastern cells per tick to reconstruct earlier strips.
  The [command proof](../../../Rule30/ForwardLoomBraidBell110DockControl.lean) uses each
  known command and its protected western continuation.
  [Verify](../../../Rule30/ForwardLoomBraidBell110DockVerify.lean) checks the integers
  by kernel reduction. [Crossing](../../../Rule30/ForwardLoomBraidBell110DockCrossing.lean)
  connects the checks to the physical orbit.
* [Absent](../../../Rule30/ForwardLoomBraidBell110DockAbsent.lean) checks all remaining
  starts in parallel using bit masks and proves the reference has no match.
* [Literal](../../../Rule30/ForwardLoomBraidBell110DockLiteral.lean) proves that the
  19-cell row word is present on every marked launch. It forces the vertical
  word for all 64 settings of the six other cells in its light cone.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_braid_bell110_literal 2 --bit 0 --check-strip
python3 -m research forward_loom_braid_bell110_literal 2 --bit 1
python3 -m research forward_loom_braid_bell110_clock 3 --bit 1 --flip 1
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_bell110_*.py'
```

The first command after the build checks both detectors at every tick and
reproduces the Lean strip data from a raw Rule 30 cone. The last twelve
vertical starts use actual samples from the following lap.
