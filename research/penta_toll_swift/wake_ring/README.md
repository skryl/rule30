# Repeated transfers between growing Rule 30 clocks

A single unedited row holds arbitrarily many digits. Each neighboring
pair repeatedly participates in an XOR. A positive condition on the
result guarantees a later report at the [same stationary alarm](../bell/README.md).
The receiver always compares the same four cells, with no clock,
changing window or external memory.

The first report still tests **A OR B**. The later sufficient
condition does not exclude unrelated reports. A programmable choice
of operation and a source-machine halt predicate remain open.

## Replay two uses of one bit

```sh
python3 -m research penta_toll_swift_wake_ring --details
python3 -m research penta_toll_swift_wake_ring --through 6000
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_ring.py' -v
```

Use the period-eight background `11100000` starting at site 0.
Set A at site 27 to one and B at site 29 to either zero or one.
At tick 722 the generated bit at site −607 is `NOT B`. Two uses
of that stored bit determine opposite readings at the station.

| Tick | Three input sites | Actual triple | Output one tick later | Stationary arrival | Channels |
| --- | --- | --- | --- | --- | --- |
| 1010 | −874 through −872 | B, 0, 0 | B at −873 | 1875 | 0, B |
| 1020 | −884 through −882 | B, 0, 1 | NOT B at −883 | 1895 | 0, NOT B |

The channels are the differences at sites `0, −8` and `−1, −9`.
The alarm reports if either differs. Its first report is at tick 40
in both runs. The two samples above are later examples, with no
assumption that the rest of the run is quiet.

Reversing **only** the generated cell at tick 722 in a comparison
run exchanges both subsequent controls, outputs and alarm samples.
In either row, reversing just one control or its output reverses
that sample. In the changed row, restoring either of those bits at
the indicated gate restores the original sample. All these are
separate sensitivity checks. No writes occur in either ordinary run.
The [3,840-cell cone](../../../Rule30/PentaTollSwiftWakeRingPacked.lean),
[both truth tables](../../../Rule30/PentaTollSwiftWakeRingTwice.lean)
and [the single-bit comparisons](../../../Rule30/PentaTollSwiftWakeRingRepair.lean)
are checked in Lean. Python tests also evolve independent full cones.

## What holds at every depth

Write `D = 8(n+3)` and use literal sites `D+3` and `D+5`. Label a
moving cell by `j = site + tick − D`. Every positive input produces
an unbounded sequence of [actual period doublings](../../../Rule30/PentaTollSwiftWakeRing.lean).
Digit `i` starts at the doubling from `5·2^i` to `5·2^(i+1)` ticks.
It flips after the shorter period. Once the first `d` digits have
settled, each block of `2^d` samples spaced five ticks apart visits
[all `d`-bit states exactly once](../../../Rule30/PentaTollSwiftWakeRingCount.lean).
The raw order need not be standard binary increment.

At the upper digit the cell immediately west is zero, so Rule 30
computes the XOR of the upper digit and a control two cells west.
For each neighboring pair there is a fixed phase at which the
[control equals the lower digit up to a fixed complement](../../../Rule30/PentaTollSwiftWakeRingDrive.lean).
On that progression every finite assignment from the lower digit
upward occurs [arbitrarily late](../../../Rule30/PentaTollSwiftWakeRingCarry.lean).
These labels and sampling dates describe the internal operation.
The receiver never needs them.

At the output date choose the [nearest reference](../../../Rule30/PentaTollSwiftWakeRingTap.lean)
strictly west of the lower digit and congruent to the upper digit
modulo eight. It lies at most eight rays west and is constant on
that progression. If the XOR output differs from the reference,
some comparison eight cells apart differs between them. Once the
gate has passed west of the station, that mismatch forces a report
by the time light can reach site 0. This is a sufficient condition
on two of the four possible operand patterns. The [stationary proof](../../../Rule30/PentaTollSwiftWakeRingStation.lean)
shows how either the control or its output changes one later channel.
The other channel can mask this change in the combined alarm. The
[combined statement](../../../Rule30/PentaTollSwiftWakeRingRun.lean)
uses the unedited row with the same two literals throughout.

## What one isolated change does

Change one settled digit in a comparison row, leaving the entire
western side untouched. That digit stays opposite forever. A finite
[backward reconstruction](../../../Rule30/PentaTollSwiftWakeRingRelay.lean)
forces at least one of the two western operands at each higher gate
to differ repeatedly.

A stronger result holds at the very next zero separator, which may
or may not itself give a period doubling. Let `p` be the source
period and `L` the distance in rays from the source to that separator.
Within `L·p` ticks the [whole intervening strip](../../../Rule30/PentaTollSwiftWakeRingReset.lean)
agrees with a half-period shift of the original row. Thereafter the
[actual XOR control differs](../../../Rule30/PentaTollSwiftWakeRingEffect.lean)
at least once per `L+1` ticks. Each such change switches whether the
stored upper bits agree at the next tick. The [physical comparison](../../../Rule30/PentaTollSwiftWakeRingPhysical.lean)
also forces recurring differences on every stationary adjacent pair
of raw cells. This last statement alone does not guarantee that the
combined alarm changes.

In the replay, the source has period 10 on ray 91. Ray 113 is the
next separator, so the delay bound is 220 ticks. The upper digit
on ray 114 has period 20. The tests check the shifted control through
the finite replay and include an example of a masked alarm change.
