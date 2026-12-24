# A new write on every pass controls the eventual return

[Two programs restore their own trigger](PERIOD20_MEMORY.md) after
160 or 2,560 ticks. One reads a changed bit on its next pass. The
other uses a stored bit to toggle a target. Both have local moving
words that signal exactly one read per enabled visit.

[A 48-tick clock alarm](CRYSTAL_STOP.md) detects the end of a pulse
train. A separate timed comparison reads a payload bit from the same
physical cells.

[A pulse train can stop a stationary clock](ECHO_STOP.md) after
any number of pulses. A 26-cell snapshot or two samples of one site
report the generated choice, with all-time silence on infinite input.

[A stationary 18-tick alarm](BELL_EIGHTEEN.md) receives a live bit
after an arbitrarily long flight. Its eight fixed sites report
forever or stay silent forever on the same two periodic exteriors.

[Five inputs feed a moving gate](METER_FORK.md), then a stationary
program. A single cell on any tick of the flight can switch the
eventual comparison after arbitrarily many subtraction digits.

[One fixed alarm](METER_AFTER.md) can follow a moving arithmetic test
with an arbitrarily long stationary register program. It catches every
high READ on the continuation and excludes accidental hits throughout.

[A stationary detector](METER_STATION.md) receives OR or NAND after
arbitrarily many arithmetic returns. The same ten cells suffice for
both gates, and every negative input stays silent forever.

[A generated NOR chooses arithmetic](METER_ROLL.md) on every return.
The current data chooses increment or decrement. Every second return
also gives a controlled toggle by the XNOR of the two original inputs.

[An unbounded sequence of physical digits](METER_FIELD.md) starts
with the instruction bits and the high bits of both accumulators.
Single-cell interventions can cancel changes at arbitrary depth.

[Three moving registers](METER_CHAIN.md) share a generated NOR with a
stationary program. The first register selects how to update the
second, whose new value helps select the next operation on the third.

[A generated three-bit instruction](METER_OCTET.md) updates a two-bit
accumulator. Rule 30 writes both registers back together, ready for
another operation on the same moving line.

[A stationary zero test with a live remainder](METER_STRIDE.md) leaves
the positive count available as a future pulse. With much wider
spacing the same controller prefix runs at every moving visit.

[One generated cell starts a stationary controller](METER_OVERFLOW_STATION.md).
A high result can start a permanent rhythm of READ reports. The same
cell can supply a carry or borrow to arbitrary-width arithmetic.

[A three-bit increment starts a second controller](METER_OVERFLOW_WIRE.md).
A single generated high can change every later instruction. Finite
programs have an all-time stationary detector for their final bit.

[A stationary overflow alarm](METER_OVERFLOW.md) checks the first
increment of a recurring three-bit register. All eight inputs share
the same receiver and differ only at the three register cells.

[A computed high steers a stationary alarm](METER_RETURN.md) while the
same bit feeds two further dispatches. The installation selects one
visit and uses its earlier drive.

[Running parity can switch a stationary alarm](METER_LIVE.md).
Each successful test of a generated bit delays all later tests.
A fixed word reports zero excess, with all-time rejection otherwise.

[Start a calculation with two request streams](METER_DISPATCH.md).
A generated NAND launches arithmetic, with one stationary result word
and all-time silence when no requests coincide.

[Test intersection](METER_INTERSECT.md) with independent 20-cell fields.
A single word signals the first shared one or a successful table lookup.

[Returning arithmetic](METER_STATIONARY.md) processes arbitrary operand
streams on the way to a fixed receiver. One generated carry can
affect every remaining digit.

[Compare two streams](METER_COMPARE.md) at one stationary site. The first
eight-tick word reports which unsigned input is larger. Equal streams
stay silent forever.

[An eight-tick receiver](METER_BEACON.md) reads the moving counter at
site zero. The same field carries a request from any distance in
a separate literal input experiment.

[Two successive gates](QUINT_WAKE_MEET.md) report at one stationary
column. The same detector tests overflow at any finite word width.

[A programmable launch](QUINT_WAKE.md) takes two literal inputs, computes
any binary Boolean operation and carries the answer to a fixed listener.

[A five-phase counter](QUINT_DIGIT.md) couples an unbounded quotient
to a ten-marker register. A stationary beat subtracts one every 12 ticks.

[A five-state moving register](QUINT.md) implements every permutation
of five states. A single generated cell can select the state that
enters an arbitrary remaining program.

[Stationary word arithmetic](WRITE.md) adds or subtracts binary words of
any width. A live one-bit register carries the result between digits.
A conditional READ reports overflow, unsigned comparison or zero.

[Live addition and subtraction](SIGNED.md) lets the current control bit
choose a direction and uses any Boolean gate on carry and direction.

[A stationary register](TOGGLE.md) reuses a physical half-adder's
sum indefinitely. HOLD, FLIP and a conditional READ run on the same
sites. A separate seven-site detector reports every carry.

[A mixed program](CHAIN.md) combines three-stage word tests and
Boolean operations. One installation runs to a stationary detector.
Another repeats its instructions forever with one live bit.

[A three-site borrow alarm](BELL.md) reports every positive
single-bit borrow at fixed sites, without knowing the first hit
or end time. Each record supplies independent operands.

[A stationary alarm](DOCK.md) receives a mixed arithmetic program’s
final register and detects it at a fixed location for all time.

[A persistent moving output](DRUM.md) rewrites the last control bit forever
and excludes premature or false matches on its moving ray.

[Serial subtraction](BORROW.md) propagates a one-cell borrow across
an arbitrary operand and restarts on the exact suffix after every slot.

[Three-bit compaction](RANK.md) writes an equally spaced unary count,
uses that new count to toggle a fourth operand and updates a fifth
operand four ticks later.

[Division and a half-adder](HALF.md) use an unbounded pulse delay to
generate a remainder bit, then combine it with two more digits while
preserving the remaining quotient in the arrival time.

[Timeout and recharge](TIMEOUT.md) tests an unbounded pulse delay,
conditionally reads fresh operands and forwards the new count to
the next test with an all-time stationary detector.

[Octave](OCTAVE.md) gives a stationary three-instruction halt test on
two binary counters and separate indefinitely repeated eight-state
transitions with moving one-hot outputs.

[A stationary tag exhaustion signal](SHUTTLE.md) covers arbitrary mixed
inputs to a restricted, parity-decidable eight-appendant source. It also
shows three output epochs of the same source on the alarm orbit.

[A streamed cross-lane pass](LOOM.md) uses a common receiver for
every word of a fixed length. Its stationary detector gives the
post-pass phase, and one generated bit controls its entire future.

For the related three-site gate on the Quick Stop oscillator, see
[stationary feedback and generated queue inputs](STATION.md) and
[detecting an empty queue without a timer](FLASH.md).
For the fitted cross-lane phase alarm and its initial-data obstruction,
see [the plate constraint](SPOOL.md).

The [steering word](../../quick_library/steer_word/README.md) has a physical
stop test. Watch site zero on every ordinary tick and look for
`10?????????0` in time order. Every question mark accepts either bit.
A match means the growing word has made the head turn back.

Here is a further property of **every run that returns**. Each completed
eleven-tick pass before the turn writes a control bit. Restoring that one
cell to its value one or two ticks earlier on a separate copy has three
consequences.

1. The corresponding control bit on **every later pass up to the turn**
   differs from its original value. All these effects follow from the
   same single change.
2. The physical turn decision becomes zero.
3. The stationary clock at site zero stays intact forever, including the
   entire history across the comparison time. The stop signal never occurs.

The actual orbit uses no edits. The comparisons identify a necessary
part of the computation. In the [earlier recurring register](../lamp_spine/README.md)
separate consecutive comparisons need not imply persistent influence.
Here a single comparison reaches every subsequent link.

## Two unedited runs

Both rows have the same period-137 left background and blank right
tail. Start the head at site 19 and load the [example word](../../../Rule30/LampStopExample.lean)
at site 49, low bit first. Only the input at site 246 differs.

| Site 246 | Tick 484, site 89 | Outcome | First completed signal at site zero |
| --- | --- | --- | --- |
| 0 | 1 | Turn after 43 rewrites | 768 |
| 1 | 0 | Lock into eastward travel after 44 rewrites | Never |

Lean proves both decisions, eventual detection in the first case and
permanent silence in the second. The exact positive date comes from
replay. The replay also checks the complete words and all 43 independent
one-cell comparisons on the positive input.

At tick 10 site 51 changes to zero. It is still zero at tick 11 when
the first pass hands it on. At tick 22 the same physical site changes
back to one. Restoring the old one at tick 11 reverses that later
one and all subsequent selected writes, suppressing the turn. Restoring the old
zero at tick 22 alone also suppresses the turn.

## The physical gate

Let j be the head site at the start of a pass that continues east.
Nine ticks later read A, B and C at sites j+32 through j+34. The
[next two ticks](../../../Rule30/LampStopGate.lean) yield this pair at
j+31 and j+32, the low cells of the next word.

```text
L = NOT (A OR B)
R = L OR (A XOR (B OR C))
```

The pair 01 in spatial order gives the [permanent eastward mode](../../../Rule30/LampStopLock.lean).
It cannot occur on a returning run. Pair 11 has just changed its
first cell from zero. For 00 the second cell changed from one to zero
a tick earlier. In either case restoring the changed cell produces 01.
Any later intact pair 00 or 11 differs from 01 at exactly its own
selected cell. This is the [persistent effect](../../../Rule30/LampStopPath.lean)
on the remaining passes, including the last pass before the turn.

## One site with two opportunities to veto a return

On a pass with no turn, A chooses **when site j+33 matters**. If A
is zero, use that site at tick nine. If A is one, use it at tick ten.
Call its value V. The [physical result](../../../Rule30/LampStopInput.lean)
at tick eleven is as follows, even when V alone is changed.

| A | Date within pass | V = 0 | V = 1 |
| --- | ---: | --- | --- |
| 0 | 9 | 11 | 01 |
| 1 | 10 | 00 | 01 |

A selected high locks the head in eastward travel. A low keeps the
possibility of a return open. The two dates are alternatives in the
physical gate. Only the fixed site-zero detector is needed to observe
an actual return.

Every selected low follows a [high at the same site](../../../Rule30/LampStopOperand.lean)
one, three or five ticks earlier. Restoring that one high for a single
tick on a separate copy has a [lasting effect](../../../Rule30/LampStopInputPath.lean).
Both opportunities are high on **every later pass**, even past the
original decision date. The output pair changes on the current pass
and on all subsequent passes up to the turn. The stationary detector
stays silent forever.

In the [two ordinary runs](../../../Rule30/LampStopInputExample.lean),
site 246 controls whether the row generates a veto. With a zero at
site 246 there are 43 selected lows. Replay finds 27 early choices and
16 late choices. In 17 cases the other opportunity holds a high.
Each of the 43 single-cell input restorations by itself prevents a
report, in addition to the 43 output restorations above. With a one
at site 246, there are 43 lows followed by a real veto, observed at
site 95 on tick 482. Every later opportunity on this orbit is high.

## Every delayed return rewrites one site twice

The [terminal prefix proof](../../../Rule30/LampStopReturn.lean) applies
to **all inputs**, with no restriction on the word length or the number
of rewrites. Of the three initial trigger codes, only the low five bits
`11001` in spatial order can appear as a trigger after a completed pass.
Every such trigger requires `0011` at the preceding boundary. The
kernel checks the eleven-tick cone against all suffixes.

Consequently if the first turn follows N ≥ 2 rewrites, the last two
writes in the path are to the **same site**, 49 + N for the standard
launch. With t = 11(N − 2) the relevant samples are

| Tick | t + 9 | t + 10 | t + 11 | t + 21 | t + 22 |
| --- | --- | --- | --- | --- | --- |
| Same cell | 1 | 0 | 0 | 0 | 1 |

The zero at t + 11 is necessary for the high at t + 22. Restoring
either result individually prevents the alarm. Earlier one-cell
comparisons reverse both results. For the 43-pass example these two
writes take place at site 92 on ticks 461 and 473. The site depends
on the run and is only used to study causality. Detection still uses
site zero at all times.

The theorem has no chosen time limit. It does not establish that
arbitrarily long returning paths exist. The 43 rewrites are one finite
witness. Repeated writes and a physical stop detector leave the
programmability of this growing word open.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.lamp_stop --path
python3 -m unittest tests.python.general.test_lamp_stop
lake build Rule30.LampStopInputExample Rule30.LampStopReturn
```
