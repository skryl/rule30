# Sending a delayed count into another register

A single Rule 30 run can tally a word, make a choice from that tally, tally
the selected word and immediately use the new tally for another choice.
Each instruction takes two equal-length words, one for a positive incoming
count and one for zero. Different instructions may use different lengths.
All counts can be arbitrarily large.

Use the representation `2h+1` for count `h`. Two copies of the initial word
and a constant one initialize it. The [divider](CARRIER29_RIM.md) produces
a departure delayed by precisely `58h` ticks, always with the same first
active word. The new step sends that word or its prior idle clock through
a 492-site strip. The strip distinguishes arrival on time from any positive
delay. Its output selects a [pair of fresh words](CARRIER29_SENSE.md).
The outgoing delay is already encoded as `2r+1` for the selected tally
`r`. No edit, observer or fresh row is needed between steps.

## Where the signals are

For an instruction starting at tick `T`, ray `n` and word length `L`, use
the convention that ray `j` is the physical site `t−j` at tick `t`.

| Event | Tick relative to T | Ray |
| --- | ---: | ---: |
| Old count's delayed departure | 3,886 + 58h | n + 5,410 |
| Generated decision bit, high for h positive | 4,125 | n + 5,717 |
| Chosen sign enters the paired commands | 4,261 | n + 5,902 |
| New count ready in the original format | 4,893 + 2,839L | n + 6,816 + 3,918L |

The first row of the table can occur later than the last. With `h=70`
and `L=1`, the next count is ready at age 7,732 and the old departure is
at age 7,946. Rule 30's one-way dependence in this frame keeps the old
delay intact. The new frontier receives the selected tally. It cannot
yet use the magnitude of the old count again.

[Launch](../../../Rule30/LampStopCarrier29RimReturnLaunch.lean) proves
the clock handoff. [Loop](../../../Rule30/LampStopCarrier29RimReturnLoop.lean)
proves the old departure and the new register together, with an arbitrary
prepared continuation. Its `operation` uses the common register instruction
interface, so finite lists of steps compose recursively. The packing
rewinds each suffix through a known clock history. Neither the observation
windows nor the row constructor asks which word will be selected.

[Edit](../../../Rule30/LampStopCarrier29RimReturnEdit.lean) additionally
proves a causal test. Inverting the single raw decision cell at age 4,125
changes the input to the paired commands to the other sign. The new
register then contains the other tally. If the two words have equal weight,
the branch changes but their counts agree.

## Replay

```sh
python -m research.general.lamp_stop.carrier29_rim_return 101 00,11 01,11 11,10
python -m research.general.lamp_stop.carrier29_rim_return 101 00,11 01,11 11,10 --edit 0
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_return
```

The first command gives decisions `101` and counts `2,0,2,2`. The second
observes and then flips the first decision, giving decisions `111` and
counts `2,2,1,2`. This diagnostic replay records moving rays. The
[stationary receiver](CARRIER29_RIM_CHOICE.md) is a separate output option.
The program consumes one fresh bank per decision. General branching back
to an earlier bank or updating a single unbounded counter in place remains
open.
