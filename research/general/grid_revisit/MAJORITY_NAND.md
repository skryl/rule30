# A controlled NAND from two stored bits

A finite Rule 30 row can hold two independent input bits through
any chosen number of 16-tick periods, apply NAND, and send its result
to the [fixed 193-site alarm](../lamp_stop/DOCK.md). The second bit
is 88 sites east of the first at each scheduled read. Changing only
the second bit at **any** of those reads reverses the future alarm
outcome exactly when the first bit is one.

A second entrance accepts a computed bit from the
[moving oscillator](MAJORITY_WORD.md). In that version any number
of controlled transfers and serial instructions can be compiled
into one row. Each transfer returns an ordinary raw bit for the
next computation, with the rest of the input available. Both
entrances use an alternating western background and blank east
when attached to the alarm.

## Raw pins and delay

For two periods the only variable initial sites are 5639 and 5621.
At tick 152 the same two values occur at 5487 and 5575. At tick
168 they occur at 5471 and 5559. At tick 284 the AND is at 5443,
and at tick 328 the NAND is at 5399. In every run the same receiver
starts at site −194.

| Initial pins | Alarm tick | Alarm after flipping site 5559 at tick 168 |
|---|---|---|
| 00 | 36391 | 36391 |
| 01 | 36391 | 36391 |
| 10 | 36391 | Never |
| 11 | Never | 36391 |

The unmodified run has no interventions. The third column is a
separate causality test. The Lean proof covers every tick, including
the infinite future when the receiver stays silent.

In general, let p+1 be the first pin. The other is at p−17.
The two possible 30-site fields at p−1 through p−30, ordered from
the lowest bit westward, are `0x2bb42493` and `0x2bb52493`.
Only bit 16 changes. A 15-tick isolation certificate proves that
this replacement leaves all subsequent western inputs unchanged.
After another three steering ticks and 128 ticks of a four-pair
clock, the rightmost 90-cell calculation agrees with the
[protected register](MAJORITY_STORE.md) on the required interval.

For a hold of n periods, the raw reads occur at t = 152 + 16j for
every j < n, at sites p+1−t and p+89−t. After the hold, the input
is ready to execute on the moving cell pair 88 sites to the east.

## How both controls feed the next instruction

Suppose the stored bits are g and u. During the periodic wait a
high guard would erase the upper information. A search kept
that guard low in the g = 1 branch by choosing successive equal pairs
at the upper input, then inverting the diagonal calculation through
44 pairs to obtain the actual western drive. For g = 0 the two
upper possibilities could merge. A 106-tick drive works for all
four states. Its lower 88 cells all become

```text
0xfc3399ed60b0d5ce87b0cf
```

with the westernmost cell at the low bit. The following two cells
are 0 and g AND u. The common strip supplies 44 further pairs and
negates this last bit. Beyond the strip, the next input tape is
arbitrary. The compiler takes its prescribed continuation, prefixes
the 44 pairs determined by the common strip, then applies 44 inverse
diagonal steps. This prevents either control from affecting later
instructions through a change in their inputs.

## From an actual oscillator

The [two-output program](MAJORITY_STORE.md) accepts a live bit b and
selects a pair (g,u) by a four-bit opcode. Its 318 ticks include a
common prefix that removes the unknown eastern history, two Boolean
instructions, a correction, and 128 clock ticks. The 150-tick NAND
operation then delivers the next state 380 sites west of the original
pair. The receiver therefore advances 88 sites relative to the old
westbound ray. Serial subtractions and Boolean commands can precede
any of these stages or follow the final stage.

For example the signed `AS` launch followed by opcodes 14 and 10
tests a real nonzero result. With input 10, the first transfer
receives one at tick 372, computes 1 NAND 1, and sends zero to the
second transfer at tick 840. Opcode 10 duplicates that zero. The
answer 0 NAND 0 causes an alarm at tick 110675. With input 11
the two transfers exchange roles and there is no alarm. Changing
the upper operand of the first transfer alone suppresses the first
alarm and leaves the other run silent.

The branch operator also admits a literal at the end of the common
175-tick prefix. At that cut the two alternatives differ at just
one site. There is no claim of a single initial site per literal
through an arbitrary preceding sequence. The raw two-pin entrance
has the stronger tick-zero guarantee.

The transfer count and hold lengths are supplied by the compiler.
These programs can run for arbitrary finite lengths. There is no
claim of autonomous iteration without a prescribed schedule, a
route from the later valuation-dependent oscillator failure, or
a new complexity lower bound.

## Reproduction

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_nand 11 --wait 2
python -m research.general.grid_revisit.grid_revisit_majority_nand 11 --wait 2 --flip 1
python -m research.general.grid_revisit.grid_revisit_majority_nand 10 --program AS --stages 14 10
RULE30_SHIFT_DOCK=1 python -m unittest discover -s tests/python/general -p test_grid_revisit_majority_nand.py
```

The native detector scan covers every tick through one beyond
the scheduled report. The all-time equivalence is the Lean result.

* [Diagonal handoff](../../../Rule30/GridRevisitMajorityHigherShiftStoreBridge.lean),
  [NAND](../../../Rule30/GridRevisitMajorityHigherShiftStoreNand.lean)
  and [transfer](../../../Rule30/GridRevisitMajorityHigherShiftStoreTransfer.lean)
* [Any finite sequence](../../../Rule30/GridRevisitMajorityHigherShiftStoreSeries.lean)
  and [oscillator to stationary alarm](../../../Rule30/GridRevisitMajorityHigherShiftStoreBeacon.lean)
* [Repeated holding](../../../Rule30/GridRevisitMajorityHigherShiftStoreHold.lean),
  [isolation](../../../Rule30/GridRevisitMajorityHigherShiftStoreLiteral.lean),
  [pins](../../../Rule30/GridRevisitMajorityHigherShiftStorePins.lean)
  and [alarm for any hold length](../../../Rule30/GridRevisitMajorityHigherShiftStoreGated.lean)
