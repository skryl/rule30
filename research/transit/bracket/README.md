# When a moving alarm sees a silent copy

A moving detector can miss the distinction between a genuine halt
and another phase of the same Rule 30 trajectory. There is a sharp
speed threshold on [Queue](../../compass_queue/overview/README.md) and the original
[Ring](../../compass/ring/README.md) pilot, even if the detector is allowed the
**entire translated spacetime future** at each test.

Let the detector begin at any integer site o. At tick t use site

    o + t − floor(t q / p)

for positive p and nonnegative q. The velocity is 1 − q/p.
The detector may know its lag k = floor(t q / p) behind the
speed-one front and the time modulo the clock period in the table.
It may accept any fixed condition on the spacetime pattern relative
to that site. One accepted occurrence at any tick counts.

| Layout and source event | Silent | Positive | Silent | Gap L | Clock |
| --- | --- | --- | --- | ---: | ---: |
| Queue with rule 1, emptying | 1 | 00 | 10 | 2,048 | 128 |
| Ring pilot, mark | 00 | 10 | 01 | 832 | 64 |
| Compact Bell, two empty rules, mark 0 | empty | 1 | 0 | 25,920 | 64 |
| Compact Bell, generated one, mark 1 | empty | 1 | 0 | 26,112 | 64 |
| Bell with two empty rules in the patch, mark 0 | 00 | 11 | 01 | 45,760 | 64 |

**If p ≥ Lq the alarm is impossible.** For example, a Ring sensor
that pauses for one tick after every 831 right steps must fail.
The result includes clockless sensors and any divisor of the stated
clock. It excludes even arbitrary disjunctions of finite patterns,
at any fixed offset. It applies to tests at individual ticks whose
results are combined by asking whether any test accepted. A state
machine processing the ordered stream of previous observations
lies outside this argument.

## Why the two silent runs suffice

The three installations in each row are phases of one master
trajectory moving right at speed one. Let the preparation ages of
the silent, positive and silent words be S−a, S and S+b. Then
L = a+b. At elapsed time t on the positive run, advancing the
first silent run to t+a gives the same master age S+t. If t ≥ b,
the second silent run at t−b also has that age. In the moving
frame, **every cell** agrees. The clock readings agree too.

When the lag stays constant for at least L ticks, one of the two
times t+a and t−b always lies in the same lag interval as t. This
aligns the absolute sites relative to the respective sensor,
copying the complete spacetime future. For the example at the
Ring threshold the two shifts are +64 and −768 ticks.

The same obstruction applies to a strip of w consecutive sites
starting at the indicated moving position, clipped to sites at
or left of o+t. The condition becomes wp ≥ Lq. At any rational
speed between −1 and 1 there is a finite width that suffices.
This assumes the test is applied at **every** available position
and receives the lag of that position. It does not receive a
separate index within the strip.

## What is sharp

For 0 < q ≤ p, equality of all data available at one test has an
exact criterion. A silent installation can copy a test only at the
same master age. The leftmost one in the translated row determines
that age. The shortest lag interval lasts floor(p/q) ticks.
A positive word can have every test copied exactly when two silent
preparations bracket its age, agree with it modulo the clock, and
are at most floor(p/q) apart.

For necessity, examine a shortest interval. A copy of its first
tick must come from a silent preparation no later than the positive
one. A copy of its last tick must come from one no earlier. At the
transition between two consecutive ticks the two silent ages differ
by at most the interval length. Equal ages are permitted if a code
has a collision.

For sufficiency use the two shifts above. Thus the smallest bracket
gives the threshold for an observer that has the whole moving row
and the lag. Below the threshold, the mathematical predicate that
accepts precisely when no silent input could have produced the
observation works. **This converse permits an unbounded predicate,
including a quantifier over silent inputs. It supplies no direct
local detector.**

On Queue, a terminal all-zero word with a smaller silent neighbor
must be at least 30 rank units above it and at least two below the
next silent word. On Ring, nonempty preparation ages occupy only
two classes modulo 832, and the empty word is isolated. For
[Bell](../../compass_bell/overview/README.md), the lower bound 45,760 holds for every
fixed marked table with a positive payload. A cluster of three
nonempty words any closer would have to agree beyond their first
two symbols. The digit weights and silence of the upper word rule
that out. The four-entry compact example uses the rules 1, empty,
empty, empty. Its marked instruction consumes a newly written one.

## Wider scope

For every marked cyclic table on each layout, a bracket exists.
The threshold may depend on the program. One can place a positive
input between the empty word and a sufficiently long all-zero
word. For the ordinary empty-tape convention a bracket exists
whenever any input fails to empty. A whole number of initial
program cycles filled with zeros preserves that outcome and
makes the preparation arbitrarily old.

## Verification

In `Rule30.Transit.Bracket` see
[geometry](../../../Rule30/TransitBracketGeometry.lean),
[the sharp criterion](../../../Rule30/TransitBracketSharp.lean),
[Queue](../../../Rule30/TransitBracketBinary.lean),
[Ring](../../../Rule30/TransitBracketHex.lean),
[all tables](../../../Rule30/TransitBracketLayouts.lean),
[Bell](../../../Rule30/TransitBracketBell.lean) and
[the moving tests](../../../Rule30/TransitBracketSensor.lean).
The main results include `Plan.sharp`, `Plan.bracket.noSensor`,
`Plan.bracket.noStrip`, `Plan.Spaced.empty`, `marked`,
`Binary.exactSpeed`, `Hex.exactSpeed`, `Chime.installed`,
`Chime.fullSpeed`, `Chime.compactSpeed` and `Chime.writtenSpeed`.

```sh
lake build Rule30.TransitBracketSensor
make orbit_fast
python3 -m research transit_bracket --backend avx512
python3 -m unittest discover -s tests -p 'test_transit_bracket.py'
```

The finite replay checks all five triples at their threshold
speeds. For each it compares 96 pairs of 22-cell rows bracketing
the changes of silent witness. The packed Bell ages exceed two
billion ticks. That case uses the [proved suffix period](../bell/README.md)
to reduce preparation, after which the native runner follows
ordinary evolution without intervention. The other four use full
installed patches.
