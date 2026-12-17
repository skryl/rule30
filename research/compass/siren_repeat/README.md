# A second chance at every odd clock phase

A first-clearance receiver can [miss forever](../siren_retry/README.md)
at period 11. Instead, two readings on one moving ray distinguish
a returning flag from either ordinary symbol and even an empty final
visit. Every odd clock period works, including 11, 13, 143 and 10,079.

**An external reader still identifies an aligned launch, selects a moving
address and determines the dates.** The theorem does not send a pulse
across the gap to a stationary clock.

## Why one ray suffices

Let m be the compiled pop count at an aligned launch, j = 3m and P
the strobe spacing. A delay of c units means P × 2^j × c ticks.
The site at time t is x = tap(j+4) + t. Adding 16 units complements
the bit and adding 32 preserves it. The tape behind the first packet
contributes a multiple of 4096 units.

| First packet | Offset modulo 32 | Result |
| --- | ---: | --- |
| Empty | 1 | Fails the guard |
| 0000 | 5 | Fails the data test |
| 1000 | 7 | Fails the data test |
| 0110 | 21 | Passes both tests |

On the reference trajectory take f(d) at offset 5+d. Find a delay
d with f(d) = f(d+2) = 1. Otherwise eight steps of size 2 from 0 to
16 would alternate and return to the starting bit, contradicting the
complement. A pair of zeros becomes ones by adding 16. Likewise choose
e with f(e) = f(e−4) = 1 using steps of size 4. The choices depend
on the program and address alone. A flag gives a low at both delays.
The guard can be omitted when a nonterminal command is certified.

## Lean and replay

* [Tap](../../../Rule30/CompassSirenRepeatTap.lean) and [Guard](../../../Rule30/CompassSirenRepeatGuard.lean)
  verify both tests with an arbitrary suffix.
* [Phase](../../../Rule30/CompassSirenRepeatPhase.lean) proves that a repeat
  interval of P × 2^(j+5) visits every residue of any odd period.
* [Hold](../../../Rule30/CompassSirenRepeatHold.lean) gives at least 1,302,649,344
  full opportunities before the next packet, even for a flag alone.
* [Result](../../../Rule30/CompassSirenRepeatResult.lean) gives arbitrarily late
  flag visits with room to skip any given finite number of readings.
* [Launch](../../../Rule30/CompassSirenRepeatLaunch.lean) proves both directions
  for any marked cyclic tag program and input. It also locates two
  flag readings whose earliest westward light-cone contact with a
  chosen site y would fall at phase 9 modulo 11. The geometric date
  is t+x−y. A [Flare receiver](../../compass_queue/flare_resend_limit/README.md)
  still needs actual qualifying lows at its entrance.

Run `make orbit_fast`, then
`python -m research compass_siren_repeat --period 11 --phase 9`.
The small board has P = 32 and x = t−25. The [replay](compass_siren_repeat.py)
visits four panel states on one orbit. These are separate calibrations
of the local lemma, not consecutive commands of one program.

| State | Guard tick | Data tick | Raw values |
| --- | ---: | ---: | --- |
| Empty | 12,417 | 22,625 | 10 |
| 0000 | 84,225 | 94,433 | 11 |
| 1000 | 86,337 | 96,545 | 11 |
| 0110 | 89,857 | 100,065 | 00 |

The [tests](../../../tests/python/compass/test_compass_siren_repeat.py) enumerate all 65,536
antiperiodic calibration words and compare the full light cone against
a clipped moving frame.
