# Two live bits plus one output on a single Rule 30 column

A four-state Mealy machine can perform **any** Boolean readout of
its register on each step, keep the entire register until the readout
is complete, and apply any next-state map. One local test at site
**−500** reports a pair consisting of the register and the output bit.
The same test runs on every tick, across all programs and initial states.

This is a reusable finite controller. The control tape is fixed at
initialization. A cyclic tag application still needs physical storage
for the rest of a growing queue.

## From truth table to packet

Let the register be a label x in 1 through 4. Match the four desired
output bits to a row of [the table](../../../Rule30/DoubleRelayMealy.lean).
The row defines an injection m into labels 0 through 4. Each step sends
three labels through [Pent](../../double_tape_pent/overview/README.md).

```text
x, x, y       where y = m(x) and y differs from x
```

The output is one if y is zero or if y is the special successor of x.
The successors for x = 1, 2, 3, 4 are respectively 2, 3, 1, 1.
The sixteen rows realize all sixteen truth tables with this same test.
Since m is injective, the next physical command can recover x from y
and apply the chosen transition. The [compiler](../../../Rule30/DoubleRelayMealyRun.lean)
uses an identity load and repeats the three operations identity, m and
transition composed with the inverse of m. Commands never depend on
which live state is reached. For an ultimately periodic program with
prefix n and period r, the compiled tape uses prefix 3n+1 and period
3r in passes. `Repeats.encoded` gives a finite encoding.

## Why the reader needs no phase

Apply the [five-symbol test](../../double_tape_pent/five_read/README.md) to the
column at every tick t. Accept exactly when it reports x, x, y at
t−13132, t−6566, t with x different from y. This uses a trailing
window of 18005 samples at one site. The test has no starting phase,
counter, truth table or instruction index.

Across a boundary the two unintended triples are x,y,z and y,z,z.
The first fails equality of the first two letters. The second fails
inequality of the last two. The [frame theorem](../../../Rule30/DoubleRelayMealyFrame.lean)
and `Execution.decoded` therefore give the following exact statement.
For each i starting at zero, the only match for step i ends on
**19698i+19201**, 497 ticks before the next full return. No other ticks
match. The reported state is the actual packet written at
**19698i+663** and the bit is that step's Boolean function of the packet.

## One generated cell redirects future reports

When the register is 1 or 2, flipping **−301** at that write time
exchanges them. [changedEvents](../../../Rule30/DoubleRelayMealySwitch.lean)
covers every tick of the resulting history, including windows straddling
the change. The original execution determines all outputs before i.
The alternative execution with the opposite live label there determines
all outputs from i onward. No command changes, and the transition can
merge states.

Run `python -m research double_relay_mealy` after building the fast helpers.
The example rotates 1→2→3→4→1 with truth tables 0000, 0001, 0010, 0011.
It starts in state 2. A diagnostic flip at tick 663 changes the first
packet to 1. Both runs measure the entire raw column.

| Completion tick | Ordinary label | Ordinary bit | Edited label | Edited bit |
| ---: | ---: | ---: | ---: | ---: |
| 19201 | 2 | 0 | 1 | 0 |
| 38899 | 3 | 0 | 2 | 0 |
| 58597 | 4 | 0 | 3 | 1 |
| 78295 | 1 | 0 | 4 | 1 |

The [tests](../../../tests/python/double_relay/test_double_relay_mealy.py) cover all 4096 pairs of
truth table and next-state map, every adjacent pair of valid triples,
and physical replays including a many-to-one transition. The two edited
runs are causal checks. The unedited run is an ordinary orbit.
