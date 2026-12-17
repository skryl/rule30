# A local warning 43 ticks before a site 3 break

Every break at tick **T ≥ 76** has a warning exactly at **T − 43**.
The test works on every initial row of the
[twenty-site receiver](../free/README.md), with any bits farther
east. There are no false warnings, including after the first break.

## Read a sliding window

On each tick t from 33 onwards check the following readings together.
The offsets in each row of the table are in the order shown.

| Site or sites | Ticks | Required bits |
| --- | --- | --- |
| 3 | t−33, t−32, t−31, t−30 | 1010 |
| 3 | t−5, t−4, t−1 | 110 |
| 20 | t−25, t−17, t−6 | 011 |
| 23, 24 | t | 11 |
| 27, 28, 29 | t | 001 |

The first three tests recognize the phase and exclude an earlier
launch still in transit. The last two predict a launch one cycle
later. The test uses no clock index, trial count or future input.

At a warning, site 25 supplies one more piece of information.

| Site 25 | Sites 21 through 29 at t, packed low site first | Operand at t+11 |
| --- | ---: | ---: |
| Low | 271 | 39 |
| High | 319 | 125 |

The current trial still misses. At t+43 an extra high at site 3
completes **11101**, and every subsequent window of 45 samples
contains an eleven-step disagreement. If the first four trials
miss, absence of all warnings is equivalent to the clock keeping
its original rhythm forever.

## Intervene on one row

On a separate copy at the warning, replace sites 27, 28, 29 by
any triple and let ordinary Rule 30 resume. Site 3 is high at
t+43 **if and only if** the triple is 001. Each alternative
causes two consecutive misses and restores the original rhythm
for at least 54 samples starting at t. A single change at 28 or
29 is sufficient, even though the current operand ends at 27.
This test allows a later launch.

The proof checks every 13-bit window at sites 21 through 33.
It pulls the possible mispredictions back one tick at a time,
allowing either eastern bit at each step. Three prior missed
cycles remove all of them. A separate check handles the seven
alternative triples.

## Raw Queue examples

| Input | Generated head | Warning | Launch | Break |
| --- | ---: | ---: | ---: | ---: |
| [1](../queue/README.md) | 98 | 605 | 616 | 648 |
| [0001](../binary/README.md) | 157 | 1276 | 1287 | 1319 |
| [0100](../binary/README.md) | 169 | 1067 | 1078 | 1110 |

For these three inputs the writer and the generated head each
admit an independent one-cell intervention preventing every break.
The warning criterion also agrees with raw marked reachability
throughout the [arbitrary suffix family](../shelf/README.md).
In particular, the productive negative tapes have no warning
ever. The moving parser certifies the Queue independently. Dates
alone do not show that a given marked bit caused a warning.

## Checks

Import [QuickStopFreeLookQueue](../../../Rule30/QuickStopFreeLookQueue.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Look`.

| Theorems | Claims |
| --- | --- |
| `next`, `accurate` | Five or six current sites after three prior misses |
| `alarm`, `late`, `states` | Sliding test in both directions and forecast operand |
| `truth`, `vetoed` | Exact test over eight interventions |
| `criterion`, `silent` | No exception after four initial misses |
| `short`, `pairs`, `shelf`, `generated` | Raw command comparisons and generated examples |

~~~sh
python3 -m research quick_stop_free_look --veto
python3 -m unittest discover -s tests -p test_quick_stop_free_look.py
lake build Rule30.QuickStopFreeLookQueue
~~~
