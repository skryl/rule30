# Two counters at the ends of one pulse train

One starting row carries a stream of five commands. Each command can
change either count by one while preserving the other, or hold both.
The two registers have no fixed upper bound. A subtraction requires a
positive register. The command stream is supplied in advance.

## Replay a program

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin A+ B+ B+ A- . B- B-
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin
```

| After | A | B | First zero probe (tick, site) |
| --- | ---: | ---: | --- |
| Start | 0 | 0 | 0, −25 |
| A+ | 1 | 0 | 1,770, −874 |
| B+ | 1 | 1 | 3,540, −1,723 |
| B+ | 1 | 2 | 5,310, −2,572 |
| A− | 0 | 2 | 7,080, −3,421 |
| Hold | 0 | 2 | 8,850, −4,270 |
| B− | 0 | 1 | 10,620, −5,119 |
| B− | 0 | 0 | 12,390, −5,968 |

The [reader](bobbin_relay_rail_twin.py) takes the raw starting row
and the number of commands. It has no access to their meanings. The
native runner samples A directly. A packed inverse scan reads B,
skipping long stretches of ordinary evolution.

## How the two counts fit together

Number rays from zero toward the left. Ray i at tick t is site t−i.
The right side of the seed is blank. At a cut n record 2 if ray
n−1 is high, 1 if only ray n−2 is high, and 0 otherwise. Reading
backwards from the starting row uses [inverse scans](GROWTH.md).
Reading forwards uses ordinary ticks. The two sequences fit together.

```text
 earlier                                      later
   ←                                             →
  reverse(M)   reverse(U) … reverse(U) | reverse(U) … reverse(U)   0
                 1 + 21j + B copies    |   118j + A copies
                            starting row ↑

  U = 020212121210212     M = 22210221020200
```

The starting row is the first trit on the right of the divider.
The diagram uses inverse time only to describe the data. Every
finite inverse observation occurs again at a specified positive
date of that same forward orbit.

The cut starts at 26, then advances 2,619 rays per command. The
counts measure the **extra** pulses beyond fixed reference lengths.
Even a decrement grows both raw lengths.

| Command | Front gain | Rear gain | Effect |
| --- | ---: | ---: | --- |
| A− | 117 | 21 | Subtract one from A |
| A+ | 119 | 21 | Add one to A |
| Hold | 118 | 21 | Keep both |
| B− | 118 | 20 | Subtract one from B |
| B+ | 118 | 22 | Add one to B |

The [two-end proof](../../../Rule30/BobbinRelayRailTwinRun.lean)
checks both gains on the very same word. The
[forward checker](../../../Rule30/BobbinRelayRailTwinMove.lean)
propagates definite high and low bits through an open boundary.
When a bit is uncertain, it branches over all locally possible
incoming trits. The [period lemma](../../../Rule30/BobbinRelayRailTwinPhase.lean)
reduces an arbitrary number of already present pulses to one
period and a residual phase. The
[rear checker](../../../Rule30/BobbinRelayRailTwinCheck.lean)
verifies inverse profiles directly.

## Read the two zeros

For step j let n = 26 + 2,619j. Both probes follow ray n−1.

* **A** is zero exactly when the cell is low at t = 1,770j. Its
  site is −25 − 849j.
* **B** is zero exactly when the cell is high at
  t = 2ⁿ − 315j − 16. The site is t − (n−1).

[Lean proves both tests](../../../Rule30/BobbinRelayRailTwinCounters.lean)
for every legal prefix. Waiting 15 more ticks per pulse on the first
side or looking 15 ticks earlier per pulse on the second recovers
the entire register up to its first marker. A finite program followed
by holds has the same two periodic backgrounds for every prefix of
a given length. Arbitrary infinite instruction streams need not have
periodic backgrounds.

## What can steer these counts today?

Two further experiments introduce data-dependent updates.

* [Front selection](../../../Rule30/BobbinRelayRailTwinLiveRun.lean)
  changes one starting cell at −46. Both alternatives reach counts
  (0, 1) at tick 29. The same 1,648-cell record takes them to (75, 12)
  or (76, 12). Tick 1,154 at site −573 gives the selected bit.
* [Rear selection](../../../Rule30/BobbinRelayRailTwinControl.lean)
  uses one common periodic tail. A bit generated at tick two chooses
  whether every 1,687-cell record adds 11 or 12 rear pulses. The
  front always gains 76. Flipping only the generated bit at site
  −26 switches the entire future sequence of comparisons.

The second experiment retains one choice indefinitely. Neither
experiment yet makes a register zero test choose a new command while
preserving both data values. The two scheduled probes require an
external observer. A stationary physical halt signal for a universal
program remains open.
