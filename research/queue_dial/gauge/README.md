# Two widths and a fixed western comparison

[Gauge](../../../Rule30/QueueDialGaugeResult.lean) follows the Penta computation
on one unedited [literal Rule 30 row](../bearing/README.md). Between
binary commands its observer retains two unary widths and the finite
appendant phase. **The only orbit decision per command is the order
of two scans against the same fixed 143-cell pattern.** That pattern
is independent of the program, input and command.

The boundary controls can be identical on arbitrarily many different
fully generated queues. The two scans can then give opposite answers,
including on the fixed five-appendant Penta table.

**The reader is still external.** Its two widths grow without bound.
It can scan arbitrarily far west and compare positions in one tick.
The separate Penta calendar selects which commands report halting.
The observer's absolute date and physical position still encode
information about the queue. Recording total elapsed time would
reintroduce the arithmetic route discussed in [Penta Path](../../penta/path/README.md).
No fixed local alarm or universality theorem follows.

## How it works

Call the widths H at the front and P at the rear. One lap means
walking a unit marker across the specified width, one unit per
ordinary tick. Widening a gauge eightfold is possible during four
laps by extending it at speeds 2, 2, 2 and 1. The [width calculation](../../../Rule30/QueueDialGaugeLap.lean)
uses only the old width. Laps restart at zero.

* Initialize both widths to 2^r, where r is one plus the total
  input and encoded program length in bits. From tick one wait two
  front laps, then append the input by the rule below.
* For each append, spend four rear laps on a zero or six on a one.
  Widen the rear gauge eightfold per bit. No orbit test occurs
  during the write.
* Coincident widths mean empty. Otherwise take four front laps,
  scan, take two more front laps and scan again. A high means the
  first mismatch was farther west on the first scan.
* Finish deletion with two more front laps on a high or four on
  a low. Widen the front gauge eightfold. On a high append the
  current rule. Rotate the program.

Scanning begins at moving coordinate −1, ordinary site t−1 at tick t.
Compare each coordinate i with Flare bit 78+i and move west until the
first difference. [West](../../../Rule30/QueueDialGaugeWest.lean) proves that
this period matches the entire negative half of every tick-one
template, including the seam at −1. At the two scan times the
mismatches are strictly west of −1. The order is exactly the
[Cursor head test](../cursor/README.md).

These updates leave no cycle-local marker position, input copy,
calibrated tap map, or cumulative time register at a command boundary.
The [Swing marker](../swing/README.md) can hold the entire arrival age.
Here the lap positions
during a given write depend only on its entering width, the selected
bit and progress through the laps.

## Where the missing bit comes from

For binary command n with live queue v, the
[path theorem](../../../Rule30/QueueDialGaugePath.lean) gives

```
H = 2^(r+3n)
P = H · 8^length(v)
elapsed since tick one = H · (body(v)+2)
```

The elapsed expression is a proof invariant. The two retained
widths encode only scale and occupied length. To see the distinction
on actual executions, use these two input blocks of the fixed Penta
table. Positions count from zero.

| Input block | Positions of highs | Generated bits |
|---|---|---|
| 0100000010 | 1, 8 | 100 |
| 0001001000 | 3, 6 | 010 |

The highs call the `10` and `0` appendants in opposite orders.
Choose m such blocks independently. After the initial 10m commands,
[all input bits are gone](../../../Rule30/QueueDialGaugeWords.lean). The
queue now contains 3m generated bits. All 2^m resulting queues
are distinct. They have identical H, P and active phase.

The [shared-controls theorem](../../../Rule30/QueueDialGaugeSharing.lean)
extends this through any common prefix of generated triples.
At the next triple the widths, phase and local waits can still
agree while the two observed answers differ. The absolute dates
generally differ. These examples use raw inputs to the actual
five-appendant source. They need no assumption about whether a raw
word is produced by the two-counter compiler.

For compiled inputs on that same table, the source terminates
exactly when a designated Penta read is high. Every sufficiently
late such read is high on termination. Arbitrary cofinal report
losses are harmless when command processing continues.

## Diagnostic and replay

A [one-cell diagnostic](../../../Rule30/QueueDialGaugeVeto.lean) at moving
site −1 on the first scan row can force either answer. Flip it
just before sampling and both mismatches are at −1, forcing low.
Flip it just after sampling and only the second mismatch is at −1,
forcing high. The two scan dates are unchanged. Ordinary operation
uses neither intervention.

```sh
lake build Rule30.QueueDialGaugeResult
python3 -m research queue_dial_gauge
python3 -m unittest discover -s tests -p test_queue_dial_gauge.py
```

The finite replay uses a smaller two-appendant table `1`, `0`.
After two deletions the inputs `01` and `10` have identical
controls H = 8,192, P = 65,536 and phase zero. The generated
decisions use mismatch pairs (−26, −27) and (−27, −26).
The native runner checks each queried western strip. The
arbitrary-length family on the full Penta table is proved in Lean.
