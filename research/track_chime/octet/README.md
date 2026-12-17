# Octet puts the cycling halt receiver on the eight-rule source row

A single unedited Rule 30 row now has both the [eight-rule
computation](../cycle/README.md) and a **live stationary three-high
receiver**. The receiver reads real cells and can change on a high.
The internal oscillator keeps switching halves even after a latch.

[Lean proves both readings on that row](../../../Rule30/TrackChimeOctetLink.lean).
They are separate statements. Universality remains open.

* The externally selected moving head samples, assigned the proposed
  arrival times, meet the 26, 23, 26 condition iff the input halts.
* At any ordinary tick, the physical detector at site −884 reports
  exactly the receiver's own latching behavior. Its first report exists
  iff the **actual local contact sequence** meets the same condition.

The missing step is to make the selected moving samples actually control
the contacts, including suppressing stray highs. No theorem currently
identifies those two streams. The same-row proof uses neither a correct
channel assumption nor a time horizon to obtain the clock.

## Layout

The sites strictly west of zero carry one ultimately periodic control,
fixed across the entire family. Sites 0 through 37 hold the initial
register label 9 with zero padding. The [literal padded header](../../track/uniform/README.md)
starts at 38. The right exterior is zero. A program or input change
requires no change to the initial receiver or its clock.

## A gate with eight input labels and nine distinct results

One [stationary gate](../../../Rule30/TrackChimeOctet.lean) returns in 14,562 ticks.
At offset 13,732 a low at site 276 requests data. In that case the
bits a, b, c at 278, 279, 280 determine the sample a AND (b OR c).
The others bypass the request. The [certificates](../../../Rule30/TrackChimeOctetCode.lean)
allow any continuation beyond each input word.

| Input label | Output |
| --- | --- |
| 5 | 13 on low, 3 on high |
| 6 | 5 |
| 9 | 11 |
| 4 | 14 |
| 12 | 10 |
| 10 | 15 |
| 13 | 0 |
| 2 | 8 |

A programmable 541,678-tick bridge follows. Nine more ordinary returns
with 442 spins each add 492,336 ticks. One [subslot](../../../Rule30/TrackChimeOctetSlot.lean)
therefore lasts exactly 1,048,576 ticks.

## Holding the stage and the oscillator together

The [register](../../../Rule30/TrackChimeOctetLogic.lean) stores one of four
[Trio stages](../trio/README.md) and one clock bit. Each block uses
two subslots. Even blocks use the active half with labels 5, 6, 9 and 4.
The first subslot tests stage 2. The second tests stage 0 on phase 26
and stage 1 on other phases. Only the focused stage asks for a value.
Odd blocks use labels 12, 10, 13 and 2. They keep all four stages
unchanged. Empty time between highs never resets the stored stage.

The [western program](../../../Rule30/TrackChimeOctetWatch.lean) repeats every
35 blocks. This reverses the clock bit. The [register proof](../../../Rule30/TrackChimeOctetCycle.lean)
finds a difference among the first twelve cells at every pair of
successive 35-block boundaries, independently of gate readings.
Thus the moving-clock argument applies for every possible eastern input.

The [all-tick alarm](../../../Rule30/TrackChimeOctetAlarm.lean) uses the fixed
379-sample test at −884. A match starts precisely at offset 16,671
in an active subslot that starts in stage 3. Once latched, at least
one report repeats every 4,194,304 ticks forever.

## What a channel must supply

The external reader still locates a command, reads its moving site
and computes the following date. Both dates and sites increase strictly.
The proposed [return timing](../../../Rule30/TrackChimeOctetRoute.lean) for
a command at site x and tick t with any common lag k ≥ 0 is

    t + 146,800,640 · (x + k).

This doubled travel time preserves order and phase modulo 35. It
lands every target in an even block because all source dates are
multiples of 4,194,304. At every requested subslot, the actual local
sample must be high exactly when a target high belongs to its block.
The conditional theorem then gives an intrinsic halt report and
recurring retries. Neither this transport nor the absence of false
contacts has been established.

## Test the gate and the detector

```sh
lake build Rule30.TrackChimeOctetLink
make orbit_fast preload_fast
python -m research track_chime_octet
python -m research track_chime_octet_run
python -m research track_chime_octet_run --east 001
TRACK_CHIME_OCTET_FULL=1 python -m unittest discover -s tests -p test_track_chime_octet.py
```

The extended replay is a gate demonstration. It starts in stage 2 at
subslot 136, already supplied with the two preceding matches. Changing
only initial site 31 produces contact 01010 instead of 01111. The
unmodified high case enters stage 3 and the next 379 measured samples
match. The other case remains in stage 2 and the samples do not match.
These rows illustrate the final transition in isolation.
