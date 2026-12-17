# Two input bits choose both writes at initialization

[See both pairs at tick 88](https://rule30.computer/#circuits?demo=growth&mode=pairfeed&t=88) · [Switch off the first write](https://rule30.computer/#circuits?demo=growth&mode=pairfeed&word=01&t=88)

Each of four initial rows runs on its own. **Only sites 36 and 48
vary.** They start at `a` and `b` and select the two possible writes
in the cyclic tag input `0a0b0` for table `(ε, 01)`.
The same fixed decoder reads the entire queue every 22 ticks.
The stopping signal is physical. Watch **site 3** every tick and
report the first `11101`. Lean proves it occurs exactly once,
32 ticks after the first empty queue.

The earlier [Tandem experiment](../tandem/README.md) suppressed
writes by modifying the running system. Here all four choices use
ordinary unedited orbits of Rule 30.

| Input | Append at ticks | Sites 36, 34 at 88 | First empty | End of 11101 |
| --- | --- | :---: | ---: | ---: |
| 00000 | neither | 00 | 110 | 142 |
| 01000 | 22 | 10 | 154 | 186 |
| 00010 | 66 | 01 | 154 | 186 |
| 01010 | 22 and 66 | 11 | 198 | 230 |

The two one-write cases share a stopping time. The sites at tick 88
still distinguish which write occurred.

## Follow a generated pair

The command deletes the first bit. On odd-numbered commands, counting
from zero, a leading 1 also appends `01`. On input `01010`, the
successive queues are

```text
01010 → 1010 → 01001 → 1001 → 00101 → 0101 → 101 → 01 → 1 → ε
```

* At ticks 22 and 66, site 38 reads `a` and then `b`. The write enable
  is equality of sites 21 and 35. It agrees with site 38 on both those
  commands. The actual selector combines enable with the decoded head
  on every nonempty command.
* At ticks 44 and 88, each successful delivery has literal bits
  `01` at sites **30 and 34**. The corresponding queue ends in
  `01` even when its length is only three.
* The unread second input is visible at sites 49, 50 and 49 on
  ticks 22, 44 and 66. Site 34 holds the first decision at tick 44,
  its complement at tick 66 and the second decision at tick 88.
* With both writes enabled, the first generated pair reaches the
  head at 110 and 132, then the second at 154 and 176.
* The first positive trial occurs on the first empty row. The
  ordinary 11-tick oscillator stays in phase until the alarm and
  loses that periodicity permanently.

There is also an arithmetic check on the raw cells. The original two
input sites 36 and 48 hold the two-bit binary sum `a+b` at tick 44,
carry first. Sites 21 and 46 have the same sum at tick 88, while
36 and 34 retain both inputs. The accepted seven-site operand is
125 for odd sums and 39 for even sums. Both cause the same delay.

## Check physical dependence

In a separate copy of each successful delivery, replace the fresh
`01` by `00`, `11` or `10` at sites 30 and 34. The immediate readout
changes only the selected suffix. The older queue, head, enable and
current receiver decision are unchanged. **All twelve replacements
make the clock continue forever.** Each altered row reaches a proven
invariant set within 31 more oscillator periods.

This tests the physical effect of changing the generated cells.
The damaged runs have no claim to correct further source steps.
The stationary tape decoder was fitted to these finite traces.
The results concern four inputs of length five. A reusable encoding
for arbitrary inputs, growing storage and an intrinsic halt signal
for an unbounded simulation remain open.

## Reproduce and inspect

Start with the [fixed western field](../free/README.md). Pack the
positive sites in increasing order, least significant bit first.
The seed with both inputs high is `0x949be54cc61a5a8e`, followed by
zeros. Lower site 36 or 48 to select a zero input.
The [simulator](quick_stop_pair_feed.py) computes queue slots and
length using only sites 21 through 51 of a single row. This external
readout checks the simulation. The site-3 alarm works without it.

```sh
python -m research quick_stop_pair_feed
python -m research quick_stop_pair_feed --edits --backend python
python -m unittest discover -s tests -p test_quick_stop_pair_feed.py
lake build Rule30.QuickStopPairFeedResult
```

* [Initial rows and replay](../../../Rule30/QuickStopPairFeed.lean) establish
  independent input bits and connect packed calculations to Rule 30.
* [Tape](../../../Rule30/QuickStopPairFeedTape.lean) checks every step against
  the source, including conditional appends and rereads.
* [Physical pins](../../../Rule30/QuickStopPairFeedPins.lean) tracks both writes.
* [Alarm](../../../Rule30/QuickStopPairFeedAlarm.lean) proves the raw sum,
  exhaustion time and unique physical signal on all four orbits.
* [Damage](../../../Rule30/QuickStopPairFeedDamage.lean) and
  [Result](../../../Rule30/QuickStopPairFeedResult.lean) verify the twelve
  separate interventions and permanent silence.
