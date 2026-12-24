# Head and halt at the current queue marker

A read-only observer can tell **zero, one or empty immediately at
command entry**. Each side of [Wake's comparison line](../wake/README.md)
needs just 13 states. To delete a bit, follow the current comparison
to its first disagreement and wait there for one pulse on a high
or three on a low. That side is the new marker. There is no echo
scan, timer at the abandoned marker, rear timeout or search for a
separate halt pattern.

[Entry.fixed and Entry.single](../../../Rule30/QueueDialFreshResult.lean)
prove that for the fixed [five-appendant source](../../penta/overview/README.md)
the observer reports empty at exactly one physical tick if the
compiled two-counter machine terminates and never otherwise.

**The distinction matters for universality.** Rule 30 evolves without
edits from a finite patch between fixed periodic backgrounds. The
observer supplies a growing line of finite comparators, a current
marker, program phase, the last head bit and a rear timer for loading
and appending. Its decisions select later observation times. Neither
the 13-state readout nor the halt signal is a raw Rule 30 word.
The [stationary relay](../tint/README.md) illustrates how much
information the schedule itself can supply.

## One physical example

Use the one-rule table that appends a zero on a high, starting with
a single one. The [native replay](queue_dial_fresh.py) gets these
values on one uninterrupted row.

| Tick at entry | Marked side | State | Decision | Next contact | Deletion complete |
| ---: | ---: | ---: | --- | ---: | ---: |
| 132 | 7 | 4 | One | 137 | 265 |
| 777 | 16 | 3 | Zero | 778 | 2,058 |
| 2,058 | 19 | 4 | Empty | — | — |

The first command spends another 512 ticks appending. The next
command consumes the generated zero and reports empty at the
instant the deletion ends. State 4 changes meaning because the prior
head changed. With the same input and the rule that appends a one,
the first three decisions are all high.

## What the 13 states mean

For this proof let the current queue be `v`, front scale `H = 2^j`
and logical age `E = H(2 + body(v))`. The queue uses the recurrence

```text
body([])   = 0
body(b::u) = 4 + 2b + 8 body(u)
```

The reader does not calculate these quantities. At side m it tests
the incoming agreement flag through that side at physical tick
`1+s+floor(m/2)` for logical age s. The eastern and western neighbors
are compared in that order. Each pair carries the result to the next
pair one tick later. The reference is installed during setup.

At the marker, matching pulses occur at the positive multiples of P,
including one at E. Let K be 4 after a low and 1 at startup or after
a high. [Head](../../../Rule30/QueueDialFreshHead.lean) proves
`P K = 2H`. Counting pulses from the end of setup through E therefore
gives exactly `K (1 + body(v)/2)`.

Keep states 0 to 4 for their exact counts. Continue through 5 to 12
then wrap 12 to 5, retaining the residue modulo eight. The test for
empty takes precedence.

| Previous head | Empty | High on a live queue | Low on a live queue |
| --- | ---: | ---: | ---: |
| Startup or high | State 1 | 4 modulo 8 | 3 modulo 8 |
| Low | State 4 | 0 modulo 8 | 4 modulo 8 |

[Register](../../../Rule30/QueueDialFreshRegister.lean) proves these
cases for every word. This compression works because every tail has
even body. All sites update uniformly. The marker only selects which
one to read.

## How the next marker is chosen

For a live queue with head b, the largest power of two dividing E
is `2^(j+1)` on a low and `2^(j+3)` on a high.
[Contact](../../../Rule30/QueueDialFreshContact.lean) proves the
first failing comparison of this very entry has that rank and lies
strictly beyond the old marker. The marker can move to the other
side of the same pair.

At the new marker the command starts halfway between two successful
comparisons. On a low the new period is 4H. Its third pulse comes
after `2H+4H+4H = 10H`. On a high the new period is 16H. Its first
pulse comes after 8H. These are precisely the two deletion delays
proved in [Delete](../../../Rule30/QueueDialFreshDelete.lean).
[Move](../../../Rule30/QueueDialFreshMove.lean) proves the full
trajectory invariant, including the existing rear sweeps. An append
of zero takes 4R and an append of one takes 6R at rear width R.
Each appended bit multiplies that width by eight.

## Two independent empty tests on the earlier layout

* [Meter](../../../Rule30/QueueDialFreshMeter.lean) uses the
  previous Wake markers. Counting through five and saturating
  suffices. Empty means the exact count 1, 2 or 4 according to the
  prior marker. This observer still uses the older echo to read data.
* [First return](../../../Rule30/QueueDialFresh.lean) needs one
  history bit per side. Test the [first mismatch](../../../Rule30/QueueDialFreshStation.lean)
  at entry. The preceding prefix must match for the first time since
  setup and match again after [a finite pulse count](../../../Rule30/QueueDialFreshTimer.lean).
  Two matches separated by d imply a match at age d by one-sided
  evolution. A first match at E therefore forces E ≤ d. Here d is
  2H, and every live word has E ≥ 6H. Conversely an empty word has
  E = 2H and the selected prefix has exactly that period.
  [Route](../../../Rule30/QueueDialFreshRoute.lean) lets the reader
  continue without waiting for a negative answer.
  [Alarm](../../../Rule30/QueueDialFreshAlarm.lean) proves exact
  termination and [First](../../../Rule30/QueueDialFreshFirst.lean)
  excludes an earlier false report from speculative later steps.

## Reproduce

```sh
lake build Rule30.QueueDialFreshResult Rule30.QueueDialFreshFirst
python3 -m unittest -v tests.python.queue_dial.test_queue_dial_fresh
python3 -m research.queue_dial.fresh.queue_dial_fresh
```

The executable checks the 13-state design. With stride one it
compares every sensed cell on every tick against the native orbit
runner. Wider examples can retain only selected dates for that
cross-check. The state machine and its finite tests are independent
of the Lean proof.
