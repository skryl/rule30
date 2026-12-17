# One stationary verdict depends on every stage

The [Fold family](../fold/README.md) can carry a parity decision
to a fixed **01 at sites 0 and 1** after arbitrarily many complete
tape generations. Which physical cells actually decide the alarm?

Every original label bit has an individual control point in the
later [Duet](../../../Rule30/CyclicScanDuetChain.lean) cascade. An edit of
any one such point on a diagnostic copy exchanges permanent silence
and a first alarm on the original report tick. This also holds for
each stored intermediate value and each updated accumulator. The
observer watches the same two cells continuously on both copies.

## Where to look

Use the fixed placement from Fold. Let m be the length of the padded
label after its first bit b. The entrance accumulator is `!b`.
Let B be the physical build time and H the physical site of the
train's coordinate zero at B.

For stage j from 0 through m−1, put s = 9j and e = 16(m+1)−7j.
If c is the arriving accumulator and p the fresh bit, the following
values occur in the unmodified row.

| Tick | Site | Value |
| --- | --- | --- |
| B+s | H+e | c |
| B+s | H+e−9 | p |
| B+s+2 | H+e−7 | p |
| B+s+9 | H+e−7 | c XOR p |

The last entry is also the next incoming accumulator. The entire
source record has already been generated before B. All four cells
above can be tested individually. An edit toggles one physical bit,
then ordinary Rule 30 resumes. There are no edits in the computation.

## Why the test works

At release, B+9m+10, the edited incoming signal is complemented,
with an unchanged region to the west and enough blank cells to
travel the whole distance to the receiver. This follows from the
exact Duet entry invariant and a light cone argument. The same
argument protects both observed sites at every tick before
contact. At contact the receiver has its original protected
western half and the opposite input. The two receiver theorems
give either a first 01 on the specified tick or silence forever.

There are 3m+1 distinct intervention events in the table and
exactly 2m+1 distinct edited rows at release. Editing p and editing
its stored copy yield identical rows by release. Assign even
addresses 2j to accumulators, including the final one, and odd
addresses 2j+1 to fresh inputs. At release and every tick t later,
the rightmost difference from the clean row is

```text
H + 9m + 10 + t + 16(m+1) − 16j − 9·(address mod 2).
```

Distinct addresses remain distinguishable even after the alarm.
This comparison uses the unedited reference and is a diagnostic.
The ordinary two-cell observer never performs it.

## What is still missing

The physical accumulator is computed in parallel from the label.
The proof does not connect an arbitrary generated tag head to this
cascade. The prepared placement still reserves a specific contact
time from the input. This settles causality for a restricted family,
leaving general autonomous halting open.

## Checks

* [Local edits](../../../Rule30/QueueDialKeys.lean) and [physical embedding](../../../Rule30/QueueDialKeysMount.lean)
* [All-time receiver](../../../Rule30/QueueDialKeysFlight.lean) and [original labels](../../../Rule30/QueueDialKeysResult.lean)
* [Persistent addresses](../../../Rule30/QueueDialKeysAddress.lean)

```sh
lake build Rule30.QueueDialKeysAddress
python3 -m unittest discover -s tests -p test_queue_dial_keys.py
python3 -m research queue_dial_keys
```

The replay independently constructs temporal columns starting at B,
then checks every wire and every edited release against the orbit
backend on a finite moving strip. One edited suffix per example is
carried through a closed 360-cell flight and tested with a shortened
two-link return. The complete preset, full return and infinite
silence are verified in Lean.
