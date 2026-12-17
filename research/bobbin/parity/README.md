# How many stored bits influence the next update?

Consider the [five-slot installation](../contact/README.md) on 11.
Its 256-tick clock has a sequence of physical sites called taps,
numbered from zero. Each moves one site east per tick. A tap keeps or
flips its value according to the OR of its two eastern neighbors.
Those two cells are the immediate physical control.

At rank fifteen this simple update has a surprising property.
On the single ordinary orbit, the first fifteen taps take every
possible bit vector exactly once during a scan of 32,768 visits.
As a Boolean function of those vectors, the actual one-tick control
has **degree fifteen**. While the generated one waits for its turn
at the head, its raw cell carries the results. Flipping that cell
before or after any of the sampled updates changes both the later
scheduled head and the stationary `011` alarm.

## An example on the growing run

Start at tick 278,390,528, the birth of the rank-fifteen high.
Visit once every 256 ticks. Relative to the target cell, the first
fifteen tap offsets in increasing rank order are

```text
34 27 26 24 21 20 17 16 14 12 9 8 6 3 2
```

Pack their values in a label with rank zero as its low bit. Two
observations on that same run are

| Tick | Label | Two eastern neighbors | Old target | Next target |
| ---: | --- | --- | ---: | ---: |
| 283,734,272 | `0x0002` | 00 | 0 | 0 |
| 285,643,776 | `0x4753` | 01 | 0 | 1 |

The labels differ by XOR mask `0x4751`. For **every** nonzero
fifteen-bit mask there are two visits whose labels differ by exactly
that mask and whose controls disagree. The [proof](../../../Rule30/BobbinParityLive.lean)
allows a second pass to prescribe the same old target value on both
visits. This second pass can extend beyond the head read at
289,400,576. It remains inside the alarm's reach.

The [replay](bobbin_parity.py) finds 24,623 toggles in the first
32,768 visits. The [phase certificate](../../../Rule30/BobbinParityMask.lean)
and [result](../../../Rule30/BobbinParityResult.lean) check the parity
for every starting offset from 0 through 255. Precisely 151 offsets
give full degree, including zero.

## Why this extends to arbitrarily high ranks

In every binary clock of this type, after `2^k` complete periods the
value at tap k is complemented and every cell east of it is unchanged.
This gives a [constructive enumeration](../../../Rule30/BobbinParityOrbit.lean)
of all `2^k` assignments to the earlier taps on each clock phase.
Every assignment occurs once per block. XOR the changes to tap k
between successive visits. The intermediate values cancel. The
endpoints differ, so the truth table has odd weight. Over the binary
field this is exactly the coefficient of the product of all k input
variables.

The changes are themselves XORs of the one-tick controls. At least
one phase therefore has odd weight. A nonzero mask that preserved the
entire truth table would pair every one with a different one and force
even weight. [The mask argument](../../../Rule30/BobbinParityDirection.lean)
makes the two witnessing visits explicit as an existence theorem.

There is even [one fixed clock phase](../../../Rule30/BobbinParityPhase.lean)
supporting arbitrarily large degrees on the same orbit. The control
sequence at each such rank has
[least period](../../../Rule30/BobbinParityPeriod.lean) exactly `2^k`
visits, including on every tail. Hence no single finite-state periodic
process predicts all those controls. The infinite-rank result does
not identify that common phase as zero.

## What is causal here?

The labels describe natural states. Other cells can differ between
two visits. The one-tick Rule 30 operation still uses only the target
and its two neighbors. Full degree concerns a truth table on a
correlated physical code. It does not mean that flipping a distant
tap instantly changes the target. [The local test](../../../Rule30/BobbinParityContact.lean)
shows that changing either neighbor when both are zero switches the
immediate update. A **separate** test flips the rank-fifteen target
to verify its downstream effect on the head and detector.

The unbounded control result holds for the physical clock on a single
growing run. The alarm connection here is proved at rank fifteen.
The decoded five-rule queue still needs a timed reader. These results
leave open unbounded physical reuse of that queue by the detector.

## Replay

Run from the repository root.

```sh
python3 -m research.bobbin.parity.bobbin_parity --mask 0x4751
python3 -m research.bobbin.parity.bobbin_parity --mask 0x4751 --target 1
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_parity.py' -v
lake build Rule30.BobbinParityResult
```

The [tests](../../../tests/python/bobbin/test_bobbin_parity.py)
walk 8,388,608 raw updates of the exact 59-cell prefix. They check
the full phase signature, tap enumeration and selected mask witnesses.
