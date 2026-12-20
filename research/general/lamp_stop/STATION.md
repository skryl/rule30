# A three-site gate drives the stationary oscillator

The [Quick Stop receiver](../../quick_stop/free/README.md) has a
physical NAND gate on **sites 21, 22 and 23**. Every cycle checks
freshly generated inputs. An ordinary hit ends the rhythm at site 3.
A miss rearms the gate and the same cells are used again. Both the
decision and its feedback take place on the unedited orbit.

This is a different installation from the [moving steering word](README.md).
Here the gate and detector both stand still.

On [Cadence Plane](INSTANT.md) the same latch determines an actual
empty queue at tick 91. Eleven fixed sites give the complete current
tape on every contact with no use of the alarm or later samples.

A [three-cell halt detector](FLASH.md) at sites 15, 21 and 22 reads
the decision the moment it is made. Check every tick, without a timer.

## What the three sites do

Use the existing western field and twenty-cell entrance. Let t = 11k
on trial k, with trial zero at initialization. After three misses the
[reachable inputs](../../quick_stop/free_wave/README.md) imply this
circuit on every trial through the first issue, or forever.

```text
                       site 21   site 22   site 23
t + 2                     A         B         C
                           \        |        /
t + 3                           G = NAND(A,C)

G high     reset at t + 11 and test new data
G low      first and only site-3 report at t + 32
```

Read site 3 **at every tick**, looking for `11101` in time order.
Equivalently look for `11011` across sites 0 through 4. Both detectors
work from startup, without a phase or trial counter. The three-miss
qualification applies to the internal gate description.

The raw local rule gives G = A XOR (B OR C). The actual triples satisfy
A OR B and, if both are high, C is high. Thus G = NOT (A AND C).
Here are all the possibilities.

| A | B | C | G | Site 3 at t + 32 |
|---|---|---|---|---|
| 0 | 1 | 0 | 1 | 0 |
| 0 | 1 | 1 | 1 | 0 |
| 1 | 0 | 0 | 1 | 0 |
| 1 | 0 | 1 | 0 | 1 |
| 1 | 1 | 1 | 0 | 1 |

All four A,C pairs appear **on a single ordinary run**. With
`0x21a5a8e` loaded from site 1 they occur at trials 3, 4, 63 and
123 in the order 00, 10, 01, 11. The last trial changes site 3 on
tick 1385. Every miss after startup takes each of the three sites
through both values within that cycle.

At any trial a separate comparison can set A and C independently by
putting A, NOT A, C at sites 21 through 23 on tick t + 2. The truth
table holds with any eastern continuation. With B fixed high, changing
C alone in the last row of the table has no effect on the next G.
This distinction matters when testing the source of a signal.

## Two literal initial bits return as separate inputs

Put `0xdaf6a5a8e` from site 1, low bit first. Set **site 39 to a**
and **site 29 to c**. Everything else is fixed through site 398.
Every cell further east may be chosen arbitrarily. All four runs
miss 24 trials and the two bits arrive at the same stationary gate.

| Initial a,c | ABC on tick 266 | Site 22 on tick 267 | Site 3 |
|---|---|---|---|
| 00 | 010 | 1 | In phase forever |
| 01 | 011 | 1 | In phase forever |
| 10 | 100 | 1 | In phase forever |
| 11 | 101 | 0 | Unique report on tick 296 |

The three silent cases enter an invariant set by trial 33. Nothing
is supplied at runtime. This finite board demonstrates independent
control of the two *internal* gate inputs on an ordinary run.

## A single-site opportunity at least every 22 ticks

At a trial boundary t, look for sites 21, 22 and 23 all high, with
24 or 25 also high. Call that an open window. The following sequence
is forced on every open window before an issue.

| Time | Site 21 | Site 22 | Site 23 |
|---|---|---|---|
| t | 1 | 1 | 1 |
| t + 1 | 0 | 0 | 0 |
| t + 2 | 1 | 0 | 0 |

The third site was high, fell, and is read low. **Restoring only
that earlier high on a comparison copy at t + 2** gives the unique
clock report on tick t + 32 and blocks the next A. No change is
made to the original. Every issue from trial 3 onward follows such
an open window one trial earlier. At the issue itself the actual
read of site 23 is high.

After two startup misses, every further miss is either open or
followed immediately by an open trial. This includes arbitrarily
late trials of a forever-quiet input. The proof works backwards
on sites 21 through 33, allowing either eastern boundary bit every
tick. There are 1,342 possible thirteen-bit words at the beginning
of two consecutive closed trials with the first a miss. One
preceding miss leaves 244 candidate predecessor words. Two leave
none. The startup condition matters. On `0x4a5a8e` trials 1 and 2
are both closed.

This bounds the time between opportunities to signal. It gives no
general mechanism for a distant program to write the needed value.
In particular an intervention could itself change the next window.

## How feedback changes the next decision

For every first issue at trial k ≥ 4, let t = 11k. The previous gate
high is necessary to generate the next high on site 21. That high in
turn is needed for the opposite result on the very same latch.

| Time | Physical observation | Effect of changing just this cell on a separate copy |
|---|---|---|
| t − 8 | Site 22 holds the previous G = 1 | Site 21 is low at t + 2 and the alarm fires 11 ticks early |
| t + 2 | Site 21 has just risen from zero | Site 22 is high at t + 3 and the clock stays in phase through t + 42 |
| t + 3 | Site 22 has been overwritten with G = 0 | The entrance resets for another trial and the clock stays in phase through t + 42 |

A postponed alarm may still occur. Only the low gate output guarantees
a unique report. For each ordinary miss after startup, forcing a low
at the same site also yields that unique report, even on an otherwise
infinite wait. The [1,006-miss board](../../quick_stop/free_span/README.md)
exercises the gate 1,004 times after startup, including the final low.
Arbitrarily late unmodified first issues remain open.

## Which writes reach this gate

On the following three queue runs, two separate comparisons invert the
writer or its generated head. Each eliminates the original marked parse
and suppresses the alarm forever. The table shows the actual triples
at t + 2, in site order 21, 22, 23.

| Tag input | Writer tick, site | Child tick, site | Ordinary ABC | If writer changed | If child changed | Ordinary break |
|---|---|---|---|---|---|---:|
| [1](../../quick_stop/queue/README.md) | 0, 86 | 98, 176 | 111 | 010 | 100 | 648 |
| [0001](../../quick_stop/binary/README.md) | 21, 110 | 157, 244 | 101 | 010 | 100 | 1319 |
| [0100](../../quick_stop/binary/README.md) | 3, 95 | 169, 256 | 101 | 010 | 010 | 1110 |

On 0001 the actual generated bit at site 244 controls **only C among
the three gate inputs** 1,132 ticks later. A and B agree on both runs.
In a separate test forcing only C low there also suppresses the
original report. The same later comparison works on 0100.

The correspondence also covers the [arbitrary suffix family](../../quick_stop/shelf/README.md).
A productive suffix there can keep rewriting forever while the gate
continues to reset. A mark is restricted to three candidates in the
initial tape. The two finite queue families have restricted program
and input formats as well. This result does not supply an unrestricted
tag halt or prove universality. The moving parsers are used in the
correspondence proofs. Neither detector reads them.

## Verification

* [Station](../../../Rule30/LampStopStation.lean) checks the two rails,
  the gate, the arbitrary suffix and both outcomes.
* [StationRun](../../../Rule30/LampStopStationRun.lean) proves the
  actual inputs, decision and changes on all three sites.
* [StationPort](../../../Rule30/LampStopStationPort.lean) and
  [StationPath](../../../Rule30/LampStopStationPath.lean) include the
  history before, during and after each comparison. Both detectors
  report once on a low. Every subsequent 45-tick window contains an
  eleven-tick disagreement.
* [StationFeedback](../../../Rule30/LampStopStationFeedback.lean)
  proves the dependency from the first G to the next A and its use.
* [StationQueue](../../../Rule30/LampStopStationQueue.lean) and
  [StationContact](../../../Rule30/LampStopStationContact.lean)
  place these results on the three queue families and check the
  generated triples. [Queue](../../../Rule30/QuickStopQueueResult.lean)
  and [Pairs](../../../Rule30/QuickStopBinaryResult.lean) already
  certify the losses of the corresponding marked parses.
* [StationWindow](../../../Rule30/LampStopStationWindow.lean)
  proves the gap bound, the effect of a single-site change and the
  window immediately before every late issue.
* [StationBoard](../../../Rule30/LampStopStationBoard.lean) gives
  the two literal sites, four outcomes and arbitrary eastern suffix.

```sh
make orbit_fast
python3 -m research.general.lamp_stop.station --long
python3 -m research.general.lamp_stop.station_board
python3 -m unittest tests.python.general.test_lamp_stop_station tests.python.general.test_lamp_stop_station_board
lake build Rule30.LampStopStationBoard
```
