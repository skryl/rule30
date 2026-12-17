# A cyclic tag counter that retries a physical halt signal

One fixed Rule 30 program decrements and increments a unary queue in a
loop. Eleven starting values run forever. Starting at zero, the first
decrement consumes the last bit at source step 13. The transmitter is
disabled at steps 13 and 14. The stopped queue survives both misses
and sends its first **0110** at step 15. A stationary detector finds
that attempt even if it was never told when the program began.

The queue size is bounded. The disabled steps are programmed in advance
and are identical on every input. This demonstrates recovery from
scheduled suppression and missed observations. Arbitrary collisions
inside the register could still destroy the data.

## What is physical

Each source step is one [Apex Bridge](../../tag_relay_apex/bridge/README.md)
table taking 541,678 ticks. At offset 662, sites −611, −612, −491 and
−387 give an ordinary four-bit number, low bit first. At that same time
site −641 is high exactly for a zero-headed queue. The four adjacent
sites −613 through −610 have the word 0110 exactly when the four-bit
number is 15. This equivalence concerns the designated launch row.

| Step of the D,I loop on zero | Queue | Number | Sites −613 through −610 | Site −884 at offset 2115 |
| ---: | --- | ---: | --- | ---: |
| 12 | 1 | 0 | 1001 | 0 |
| 13 | Empty | 13 | 0011 | 0 |
| 14 | Empty | 13 | 0011 | 0 |
| 15 | Empty | 15 | 0110 | 1 |

The [rolling detector](../../../Rule30/HiddenTileHollyApexFilter.lean) reads
only site −884. At each candidate tick it requires 0111001 followed by
highs at offsets 88 + 303j for j from 0 through 485. These 493 samples
span 147,044 ticks. The [proof](../../../Rule30/HiddenTileHollyApexAlarm.lean)
covers every possible start. During the first 394,913 ticks the launch
trace is known. At a later candidate, at least one required high lands
inside the next launch's 401-tick blank strip. This rules out accidental
matches in the gap and across command boundaries. On the example the
first start is at tick 8,127,279 and its last sample at 8,274,322.

## What the counter computes

Each request begins with one of three cyclic tag appendants and
continues with twelve empty appendants. Each step deletes one head
and appends its word only if the deleted bit was one. Empty is
absorbing. At request boundaries value v is a queue of v+1 ones.

| Request | Appendant | Effect on values 0 through 11 |
| --- | --- | --- |
| D | Twelve ones | Decrement. Zero empties. |
| H | Zero then twelve ones | Hold. |
| I | One, zero, then twelve ones | Increment. Eleven overflows. |

Overflow leaves a zero followed by twelve ones. Its zero suppresses
the next selected appendant and the next twelve forced pops empty
the queue. During a request the label can depend on its command
and cursor. [The checked decoder](../../../Rule30/HiddenTileHollyApexCounter.lean)
recovers the actual queue, up to 25 bits, at every step. This is a
restricted set of words. It does not hold 25 independent bits.

[The retry logic](../../../Rule30/HiddenTileHollyApexRetry.lean) gives the empty
queue two encodings. Label 13 is quiet and 15 transmits. Both enter
the same next state on every command. Every mask is independent of
the initial queue. At no time does an external reader decide whether
to emit the alarm.

For every positive-length repeating script with at least one open gate,
[onExteriors](../../../Rule30/HiddenTileHollyApexScript.lean) gives one pair
of periodic exteriors shared by all fourteen starting queues. For
every cutoff, there is a detector match at or after it exactly when
the source queue ever empties. This covers arbitrarily many missed
early readings. Each script may require different exteriors.
[The D,I example](../../../Rule30/HiddenTileHollyApexExample.lean) verifies
the two suppressed launches, first successful attempt and the absence
of alarms on all eleven healthy inputs.

## Check it

```sh
lake build Rule30.HiddenTileHollyApexExample
make orbit_fast preload_fast
python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_retry.py'
python -m research hidden_tile_holly_apex_retry
```

The last command runs a large light cone. It starts at step 12,
immediately before the pop that empties the queue. It checks the
register, all 400 pulse cells and the detector samples on each of
four consecutive visits in a single unedited orbit. Use `--value 1`
for a surviving input. The Lean proof covers the initial twelve
steps as well, every intervening tick and infinitely many retries.
