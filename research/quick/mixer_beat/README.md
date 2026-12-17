# Listening to the autonomous sampler at one cell

Watch **site 1** from tick zero. Read the last six bits in time order.
The word `111001` reports that the [Mixer](../mixer/README.md) has sampled
a high at site 10. The observer needs no instruction counter, input
length, start pulse or other column.

The sampler tests site 10 every 108 ordinary ticks, starting at tick 49.
If its first high is at tick S, the first word ends at S+53. Further
words end exactly every 108 ticks. With all samples low, the original
clock at site 1 runs forever, in this order from tick zero.

```text
011000000000001011000000000001011010000111100000000001
011000000000001011000000000001011001011001011100001101
```

Concatenate the lines. After the first positive sample, just one bit
of this cycle changes, the low at offset 102 becomes high. The
controller remembers the result even if every later sample is low.
This is a phase-specific change to another periodic trace. A lag-108
comparison by itself will fall silent again. The six-bit detector
keeps firing once per period.

## What is prepared

Fix the Mixer's sample/emit rail through site 0, then put 39592
at sites 1 through 16, low bit first. **Every site from 17 onward
is free.** This includes any finite patch, an infinite periodic tail,
and even an arbitrary infinite row. Only the first two cases with
fixed exteriors are relevant to a finite input compiler. The theorem
allows the eastern material to evolve normally. It supplies no series
of inputs after initialization.

For example, use [these thirty initial rows](../arrival/README.md). The
reference first samples a high at tick 3,181. The five-site report is
at 3,233 and the six-bit word ends at 3,234. A single initialization
change selects any earlier slot. The common left rail is ultimately
periodic. All thirty rows have a blank right tail from site 923.

## Why six samples

Every five-bit window that can ever occur at site 1 already appears
on the reference row starting before tick 108. Even a set of accepted
five-bit words would give an early false report there. Among six-bit
windows, exactly one word occurs outside this early collection,
`111001`. This bound concerns a time-independent decision based only
on consecutive samples of site 1. It permits no extra state or clock.
A different column or controller can have a shorter detector.

## Reproduce

```sh
make orbit_fast
python3 -m research quick_mixer_beat 29
python3 -m research quick_mixer_beat 0
python3 -m unittest discover -s tests -p test_quick_mixer_beat.py
lake build Rule30.QuickMixerBeatMinimal
```

* [Clock](../../../Rule30/QuickMixerBeatClock.lean) proves the entire trace
  using the two 54-tick instructions, including the startup.
* [Read](../../../Rule30/QuickMixerBeatRead.lean) proves the unrestricted
  eastern continuation, timing and infinite silence criteria.
* [Minimal](../../../Rule30/QuickMixerBeatMinimal.lean) compares the languages
  of five and six samples. [Alarm](../../../Rule30/QuickMixerBeatAlarm.lean)
  relates the detector to the spatial word and the thirty examples.

The sampling loop has no deadline. It is still open how to supply a
genuine tag halt event to this sampler and prevent every unrelated
positive sample on nonhalting runs. The conditional infinite silence
theorem alone gives no such input construction.
