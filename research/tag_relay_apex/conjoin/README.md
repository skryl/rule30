# Two adjacent input cells decide Bobbin exhaustion by AND

Use the unmodified [Bobbin](../../forward_loom_bobbin/overview/README.md) rules
`(10000,00100,01000,0,00110)`. Start with the nine-bit queue
`010a0000b`. On an ordinary Rule 30 row the inputs are **a at
site 110 and b at 111**. Every other site is common to all four
rows. At **tick 376109**, the raw value at **site −884** is
`a AND b`.

| a | b | Queue at command 10 | Queue at command 17 | Queue at command 22 | Eventual behavior |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0100 | 0000100 | 0000100 | Never empty |
| 1 | 0 | 01000 | 100 | 00000100 | Never empty |
| 0 | 1 | 01000 | 100 | 00000100 | Never empty |
| 1 | 1 | 010000 | 0100 | empty | Empty from 22 on |

Each command index counts the number of source bits already
retired. An empty queue remains empty. The output is the actual
empty-queue marker on command 22. The same rows also have
[unclocked beacon](../beacon/README.md) detections exactly
on the empty visits, starting observation after a fixed 234-tick
opening. The beacon needs only the column at −884.

## Why the zero write matters

At source commands 3 and 8 Bobbin uses its fourth rule. A high
writes one zero and a low writes nothing. With a high first
operand, both possibilities for the second operand have the
same old suffix `001000` at command 8. An append makes that
suffix one bit longer. The extra zero changes the phase at which
a later generated high returns.

| Command | Input 10 | Input 11 |
| --- | --- | --- |
| 8 | 0001000 | 1001000 |
| 9 | 001000 | 0010000 |
| 10 | X | X0 |
| 12 | 000Y | 0000Y |
| 17 | 100 | 0100 |
| 18 | 00X | 100 |

Here X = `01000` and Y = `00100`. At command 17 the first
trajectory uses the high from Y to append X. On the second
trajectory the high is one command later, so it writes only
a zero. The latter queue finishes draining at command 22.

The physical head on command 8 is site 165 at tick 152498.
**Flipping this one cell exchanges both futures**, 10 to 11 and
11 to 10. At the next read the old suffix is intact and the
choice of zero append is reversed. At tick 376109 the result
at −884 is the opposite of the original b. This is a diagnostic
intervention on a second trajectory. The AND result uses no
interventions.

## Installation and decoding

The opening reads `0100ab11` at sites 106 through 113. The
western plate uses 44675 in 18 cells for ten ticks, then fourteen
612993 spins. The input theorem permits any common eastern tail
past the aperture. The four outcomes are carried by one fixed
western continuation. The continuation repeats the ten commands
below forever. Two passes of the five-rule program take 169672
ticks. No key depends on a source bit or a computed successor.

| Command mod 10 | First key | Second key | Extra spins | Ticks |
| --- | --- | --- | --- | --- |
| 0 | 228525 | 7169 | 7 | 17294 |
| 1 | 207652 | 75556 | 5 | 17122 |
| 2 | 23202 | 70467 | 4 | 17036 |
| 3 | 85336 | 70467 | 0 | 16692 |
| 4 | 255473 | 523775 | 1 | 16778 |
| 5 | 42074 | 70467 | 0 | 16692 |
| 6 | 103835 | 70467 | 1 | 16778 |
| 7 | 10836 | 70467 | 3 | 16950 |
| 8 | 446084 | 523775 | 7 | 17294 |
| 9 | 189329 | 273465 | 4 | 17036 |

The first two keys are followed by 234614, 5467 and thirteen spins,
as in [Braid](../braid/README.md). For k extra spins, at local
tick `16432 + 70k` the eight cells from `109 + 7k` to
`116 + 7k` encode the complete current queue using the command
index modulo ten. The last of those cells is the literal head,
low on empty. The count and locations of the reads depend only
on the cyclic keys.

* [Source](../../../Rule30/TagRelayApexConjoinSource.lean) proves the
  source exhaustion equivalence independently of the physical
  rows.
* [Port](../../../Rule30/TagRelayApexConjoinPort.lean) proves literal
  single-site independence and transport. Its additional flight
  interface is conditional on the eight-cell input appearing at
  the aperture. The AND theorem starts at the aperture directly.
* [Conjoin](../../../Rule30/TagRelayApexConjoin.lean) proves the physical
  transitions. [Read](../../../Rule30/TagRelayApexConjoinRead.lean) proves
  the complete FIFO equation and the head at every command.
* [Run](../../../Rule30/TagRelayApexConjoinRun.lean) gives one pair of
  periodic exteriors and exact unclocked detections.
* [Flip](../../../Rule30/TagRelayApexConjoinFlip.lean) proves both directions
  of the edit, retained suffix and changed later write.
  [Output](../../../Rule30/TagRelayApexConjoinOutput.lean) proves the fixed
  site AND result and its edited counterpart.

These four inputs form a closed family with at most 12 bits of
queue storage. The result does not extend to arbitrarily long
Bobbin inputs. The common eventual western period has an existence
proof. Replays use exact finite light cones.

## Replay

```
python -m research tag_relay_apex_conjoin
python -m research tag_relay_apex_conjoin --flip
python -m research tag_relay_apex_conjoin 11
python -m unittest discover -s tests -p test_tag_relay_apex_conjoin.py
```

The default replay checks 23 physical commands on each of the
four inputs. The second invocation compares the two edited cases.
With a pair argument the replay prints each complete queue and
its physical visit time.
