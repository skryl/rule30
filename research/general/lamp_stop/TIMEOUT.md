# A physical timeout, conditional loads and a new count

A phase-34 pulse can be late by any number of periods. A short receiver
converts that lateness into a branch, performs conditional operations
and hands their accumulated delay to another receiver. The entire program
runs once on the initial Rule 30 row. Its finite stages are installed ahead
of time. **Each timeout consumes the old count.**

## What the receiver accepts

The state at a moving port is a count k and a bit d. Relative to the
stage's nominal clock, the first pulse arrives after 34k ticks if d is
one, or 34k + 12 ticks if d is zero. The two pulse forms have different
local words. All earlier effective pairs follow the same 34-tick clock.

| Stage | k = 0, d = 1 | k = 0, d = 0 | k positive or no pulse |
|---|---:|---:|---:|
| `Z` tests zero and live | 1 | 0 | 0 |
| `P` tests positive | 0 | 0 | 1 |

The [two preparations](../../../Rule30/LampStopOctaveTimeoutCheck.lean)
are based on the same 1,194-cell section. The first 34 idle ticks
alone force the late response, even if nothing ever arrives. The
output is an ordinary one pulse at 871 ticks or a zero pulse at 883.
A [preparation for arbitrary nominal dates](../../../Rule30/LampStopOctaveTimeout.lean)
uses the initial clock and deadline. Its contents are independent of the
unknown delay, the data bit and the future pulse.

## The next instruction

A stage can have any number of the existing
[conditional fetch jobs](../../../Rule30/GridRevisitPhaseForkFetch.lean).
Each job on bit b adds one unit of charge if b is zero. Conditional load
of a gives `!b && a`. NAND gives `!(b && a)`. The count at the next
stage is the sum of those charges less a fixed safe bias, and its bit
is the last job's result. For stages with no jobs the new count is zero.
The [handoff](../../../Rule30/LampStopOctaveTimeoutStage.lean) restores
the same phase-18 input protocol at a predetermined date, leaving the
entire later installation available to the west.

For example, `Z1 P1 P` means zero-and-live followed by conditional
load of one, then positive followed by another such load, then positive.
An immediate high data bit yields counts 0, 1, 0 after those stages.
The last bit is one. A late first pulse yields 1, 0, 0 with last bit zero.
The last stage makes a fresh decision using the charge generated in
the preceding stage.

The [source](../../../Rule30/LampStopOctaveTimeoutSource.lean) is the
first-query lookup followed by any initial list of jobs. Address k adds
270k delay units. A missing query reaches the first timeout as late.
Changing a request or its payload leaves the whole western preparation
unchanged. Finitely supported banks have fixed periodic exteriors. The
first request location need not be bounded in advance.

The [stationary alarm](../../../Rule30/LampStopOctaveTimeoutProgram.lean)
fires at exactly its program-dependent report date if the final count
is zero and the final bit is one. Otherwise it remains silent at every
time. The proof includes ticks preceding the first command. The 193-cell
detector starts at site −194.

## Where the decision becomes a single cell

For a stage with a job, the fresh decision appears at site j − 498
after 1,371 ticks, with j the physical port at the start of this stage.
The [intervention theorem](../../../Rule30/LampStopOctaveTimeoutEditAlarm.lean)
allows replacing this one cell in a diagnostic copy, holding every
other cell fixed. The jobs, subsequent stages and all later alarm
ticks then agree with the forced control. No intervention is used by
the ordinary program.

| AVX-512 replay | First decision | Next decision | Final contact | Sampled alarm |
|---|---:|---:|---:|---:|
| Request 1, data 1 | 1 | 0 | 0 | 2,629,647 |
| Same, flip first generated bit | 1 before edit | 1 | 1 | Silent |
| Request 01, data 11 | 0 | 1 | 1 | Silent |
| Request 0, data 1 | 0 | 1 | 1 | Silent |

The first decision is at tick 13,197 and site 388,937. The second
is at tick 24,119 and site 385,245. The final inverted contact
is at tick 34,541. The full replay checks the alarm on its report date
and the adjacent ticks. Lean supplies the all-time exclusion.

## Why preserving the entire delay is harder

For a [fixed n-cell interval](../../../Rule30/LampStopOctaveTimeoutCycle.lean)
west of the effective clock, every initial interval returns in the moving
frame after 34 × 2ⁿ idle ticks. Each next cell is XORed with the OR of
the two cells to its east, so each extension can at most double the period.

The [collision theorem](../../../Rule30/LampStopOctaveTimeoutLimit.lean)
compares a late pulse after such a return with an on-time pulse. Because
the interface permits arbitrary eastern continuations, the early one can
be given exactly the same continuation as the late one. The output pulses
must match in state and latency relative to arrival if the output remained
cold throughout the delay. This rules out a fixed-width, uniform zero test
which also passes on the unbounded delay up to a branch-dependent constant.
It does not cover changing the width, using specially correlated eastern
tails or passing a quotient while testing a residue.

## Reproduce

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.octave_timeout
python -m research.general.lamp_stop.octave_timeout_replay 1 1 Z1 P1 P
python -m research.general.lamp_stop.octave_timeout_replay 1 1 Z1 P1 P --flip 0
python -m research.general.lamp_stop.octave_timeout_replay 1 1 Z1 P1 P --alarm
python -m unittest discover -s tests/python/general -p test_lamp_stop_timeout.py
```

The short replay stops at the contact. Constructing the full stationary
alarm is slower. The replay uses zero bias and one operand record
per job. The Lean theorem also covers independent skip records and any
safe fixed bias.
