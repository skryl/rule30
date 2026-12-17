# Three highs with only two stationary instructions

For both [eight-rule compilers](../../double_relay_bobbin_track/overview/README.md) and
both fixed interpreters, supply one bit per raw cyclic-tag command.
The same nine-state station detects the first
[three-high progression](../../double_relay_bobbin_track/three/README.md)
at command offsets 0, 10 and 20. There is no phase or program input
to the station. It keeps reporting after any number of missed alarms.

There are two orbits. [Spur Walker](../spur/README.md) reads one
cell on the standard blank-tail Queue for each raw command. Its
moving position and increasing sample date are externally calculated
from the program, input length and earlier samples. A **separate**
stationary receiver installs the resulting bit stream as western
control. Its alarm is physical. The link from the moving samples to
that control still requires an external reader. General supplied
streams have no proved periodic exterior.

## How nine states suffice

Start with a counter equal to two and an unset flag. One operation
corresponds to one deleted bit, including every padding zero.

* A low increments the counter modulo four.
* A high checks whether the counter equals one. A match with the flag
  already set latches the alarm permanently. Otherwise the match
  becomes the new flag and the counter resets to zero.

Two successive highs on a Track run have between six and twelve
intervening zeros. Only nine of these zeros give a count of one
modulo four. Thus two successive matches mean exactly two gaps of
ten commands. Conversely the lower bound of seven commands between
highs rules out a fourth high inside either gap. The first high
comes at command zero or one, so the initial counter cannot produce
a false match.

The [gap invariant](../../../Rule30/ForwardLoomTrio.lean) and
[finite detector](../../../Rule30/ForwardLoomTrioLatch.lean) cover every
command. This reduction of memory uses the bounds on Track inputs.
It is unsafe as a three-high detector on unrestricted binary streams.
[Clock.exact](../../../Rule30/ForwardLoomTrioClock.lean) allows unrestricted
bits after the source empties, since a valid triple already occurred.

## Physical latch

[These two programs](../../../Rule30/ForwardLoomTrioGates.lean) each take
eight visits of 12,287 ordinary Rule 30 ticks.

| Input bit | Eight operations |
| --- | --- |
| 0 | 5 25 25 1 8 3 23 4 |
| 1 | 5 1 26 6 11 6 26 13 |

The first operation checks the previous state. The other seven always
keep the alarm quiet, even if an intermediate state reaches phase four.
[The all-time theorem](../../../Rule30/ForwardLoomTrioAlarm.lean) covers both a
fixed 4,580-cell spatial pattern and a 4,096-tick vertical word at
site −869. Each matches at exactly the times

    98296 k + 952

for which the first k bits already include a triple. A high goes
missing at site −869 at 98296 k + 1438 under exactly the same condition.
The first alarm for a triple ending at zero-based command j uses k = j+1.

[The edit test](../../../Rule30/ForwardLoomTrioEdit.lean) applies just before
any first completing high. At this point the physical register has
phase three. Set site 7 high and leave the entire command program
intact. That changes the register to phase zero. The unchanged high
now produces phase six and the first alarm is absent. This diagnoses
the dependence on stored history. It does not rule out a later alarm
on the edited trajectory.

## Checks

Import `Rule30.ForwardLoomTrioEdit`. In `Rule30.ForwardLoom.Trio`,
[binary, twin, fixed and fixedTwin](../../../Rule30/ForwardLoomTrioWalker.lean)
each give three halting equivalences on the moving samples, covering
the raw triple, the latch, and the separate receiver's detector.

```sh
python -m unittest test_forward_loom_trio
python -m research forward_loom_trio
make orbit_fast preload_fast
python -m research forward_loom_trio --all
```

For the small payload 00100 the literal command replay on 00000
first triggers at command 170, predicting tick 16,809,568 on the
receiver. Input 00100 has no hit in 1,200 commands. The exact
nonhalting recurrence follows from
[Anchor](../../../Rule30/TrackSignalAnchor.lean).
The raw orbit checks run all eighteen register and input pairs,
checking every intermediate visit and the next complete detector
windows. They also run the one-cell veto. Each cone covers one
instruction and its next probe. The longer replay uses the certified
transition tables.
