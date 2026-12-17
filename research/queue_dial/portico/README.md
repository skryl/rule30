# An untimed return after every Penta opening

[Portico](../../../Rule30/QueueDialPorticoResult.lean) uses the
[Bearing seed](../bearing/README.md) with a different moving launch
schedule. At a genuine command opening the reader can follow this rule.

1. Watch a finite moving strip on **every ordinary Rule 30 tick** until
   it first matches its tick-one template.
2. On that tick compare the single cell immediately west of the strip
   with its tick-one bit. Equality means the head is high. Inequality
   means it is low.

There is exactly one first match, strictly after the opening and
strictly before the next command. No relative appointment, strobe
counter or stopping deadline enters this test. The delay depends on
the entire live tape.

**The opening and the strip are still external.** The reader must
identify a genuine launch on the correct moving ray and compare a
strip whose width grows with the command number. Launch arithmetic
continues to encode the tape. This supplies no fixed local alarm.

## The clock and the strip

At binary command n let j = 3n, w be the initial input, v the live
tape and R the maximum appendant length. P is the base period.

```
L = j + 3 (length(w) + R j) + 8
K = 2^(L+j)
a = 2^j (1 + body(v))
A = (1 + 1001 · 2^L) a
opening tick = 1 + P A
```

The [age change](../../../Rule30/QueueDialPorticoAge.lean) multiplies by an
odd factor determined from rank and static dimensions. No branch
decision enters the factor. The added term vanishes in every bit
used to read the current tape. The [path](../../../Rule30/QueueDialPorticoPath.lean)
has the same unambiguous moving parse and a unique positive wait.

Take the tick-one row in right-moving coordinates. Let i be the
rightmost site that changes on this row after 2PK ordinary ticks.
The [guard](../../../Rule30/QueueDialPorticoStrip.lean) compares sites strictly
east of i through the final header sentinel. Everything farther east
is already zero. The comparison is exact at all times. It succeeds
precisely at multiples of 2PK from tick one. The adjacent untested
cell i alternates at successive matches.

## Why the first match gives the head

We have `0 < a < K`. At opening, elapsed time since tick one is

```
P a + P K · 1001 (1 + body(v))
```

A live tape begins with bit b and has `body(v) = 4 + 2b + 8 body(tail)`.
The multiplier of PK is odd. The [first return](../../../Rule30/QueueDialPorticoRace.lean)
takes P(K−a) ticks, and its index in the sequence of matches is

```
(1001 (1 + body(v)) + 1) / 2
```

This index is even exactly on a high. Later matches would give both
answers. The requirement to take the first one after a genuine
opening matters.

A [diagnostic flip](../../../Rule30/QueueDialPorticoVeto.lean) at cell i on
the opening row preserves every guard comparison and reverses the
decision. Ordinary execution uses no interventions. At the universal
Penta report indices the test eventually gives only highs on a
terminating run and always gives lows on a nonterminating one.

## Independent checks

```sh
lake build Rule30.QueueDialPorticoResult
python3 -m research queue_dial_portico
python3 -m unittest discover -s tests -p test_queue_dial_portico.py
```

The small one-rule examples independently verify a full moving suffix
period and remove complete periods before opening. The replay tests
every tick from the opening and checks the matched strip and the
diagnostic reversal using AVX-512. The initial zero and one give delays
16,344 and 16,328. Two generated commands use a reduced scale to keep
the physical replay small. The general compiler and all-tick proof
are in Lean.
