# A generated address can choose an entire continuation

Put two equal-length programs on the same initial Rule 30 row.
Neither program knows which one will run. Two single-cell inputs p
and q at sites 2568 and 2570 generate **p AND q at site 2562 on
tick 13**. A zero chooses the left program, a one the right.
Either choice can lead to exhaustion or continued operation.

Each program is a [five-rule NAND fold](FOLD.md). Its first two
bits are operands a and b. Its remaining letters are data. The
selected result is `(a AND b) OR any(data)`. Both programs can
have any number of data letters, provided their lengths agree.

## A causal test arbitrarily far into the run

For every k at which the selected running total is still zero,
after k data letters, the cell at **site 4653** is the complement
of the original selection. Its time is

```text
204061 + 278148k
```

Make a separate copy and change just that cell. It now reads from
the opposite page starting **at the next unprocessed letter**.
All earlier work remains in place. Even the remaining command
sequence is unchanged. The next stationary packet is ready 10075
ticks after the change. The fixed alarm recognizes any high in
the newly selected suffix. The ordinary trajectory uses no edits.

The [packet proof](../../../Rule30/BobbinRelayPageSwitch.lean)
checks both polarities of the switch. The [suffix proof](../../../Rule30/BobbinRelayPageReturn.lean)
follows the new path through the last report and rules out later
false positives. The [delay family](../../../Rule30/BobbinRelayPageDelay.lean)
uses n low letters on both pages, followed by opposite last letters.
Every one of the n+1 returns has this causal property on the same
ordinary run. Changing any one of them in its own diagnostic copy
reverses the answer.

For example, choose left page `0000` and right page `0001`.
Both begin with operands 00 and a zero data letter. Only the
second data letter differs.

| Inputs | Intervention on a separate run | Alarm start ticks |
| --- | --- | --- |
| 11 | None | 701860, 840934 |
| 11 | Flip site 4653 at 204061 | None |
| 11 | Flip site 4653 at 482209 | None |
| 01 | Flip site 4653 at 482209 | 701860, 840934 |

The opposite experiment also works. With left page `11` and
right page `10`, a high generated AND **inhibits** the alarm.

## Stationary register

The initial packet comes from the [literal gate](../../../Rule30/BobbinRelayGate.lean).
Every 69537 ticks beginning at tick 5525, sites 4, 6 and 7 show
the three returning bits. Let r be the physical page choice, z the
running total and d the next letter of the selected page. All but
the first table use the physical state of the preceding turn.

| Register turn | Sites 4, 6, 7 | Operation |
| ---: | --- | --- |
| 0 | State 2 if r, else state 3 | Receive the AND |
| 1 | r, 1, a | Load the selected first operand |
| 2 | r, NOT z, NOT z | NAND the retained a with b, giving NOT z |
| 4k+3 | NOT r, NOT z, NOT z | Check the other address polarity |
| 4k+4 | r, NOT z, NOT d | Read from the active column |
| 4k+5 | r, 1, z OR d | NAND the stored complements |
| 4k+6 | r, NOT (z OR d), NOT (z OR d) | Save the new complement |

After L letters the turn 4L+3 check is followed by the final NAND.
Turn 4L+4 has state 4 on a positive result, state 0 otherwise. The
[compiler](../../../Rule30/BobbinRelayPages.lean) has one table for
each pair of literal inputs, one per data pair and fixed tables
for the other operations. The label r is carried by the register.
Only the initial two eastern sites depend on p and q.

Two consecutive address checks ensure either page can report as
soon as its total becomes positive. [Every tick](../../../Rule30/BobbinRelayPageSignal.lean)
is covered. If the selected total is first positive after k data
letters, the first alarm starts at 145564 + 278148k on the right
and 215101 + 278148k on the left. The last possible report is at
284638 + 278148L. The western period is 101, the east is blank,
and a single finite [encoding](../../../Rule30/BobbinRelayPageOrbit.lean)
covers all inputs and both pages.

## Matching the actual five-rule FIFO

The [source dispatcher](../../../Rule30/BobbinLogicReturnGate.lean)
places a generated high on the chosen side of its common page
at sweep 15. The [matching theorem](../../../Rule30/BobbinRelayPageSource.lean)
identifies that choice with the same physical site on tick 13. From
source sweep 24, the live FIFO agrees literally with the chosen
program, including its command phase, from its first command.
All 2 + 3L selected NAND highs then correspond to ordered physical
sites on this one run. The [trace theorem](../../../Rule30/BobbinRelayPageTrace.lean)
also identifies both generated NAND operands coexisting in the
three-bit register before each merge.

The fixed horizontal and single-column alarms each agree with
exhaustion of the combined source. They need no sweep counter or
gate schedule. The schedules identify the particular source commands
that the physical register implements. Other source steps are omitted.

The continuing register stores three bits. The two input columns and
their length are supplied at initialization. The family has unbounded
possible delay, but the working storage in this construction is
bounded. An unbounded, autonomously rewritten continuation remains
open.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research.bobbin.relay.bobbin_relay_pages 11 000 001 --scan --source
python3 -m research.bobbin.relay.bobbin_relay_pages 11 0000 0001 --scan
python3 -m research.bobbin.relay.bobbin_relay_pages 11 0000 0001 --flip 1 --scan
python3 -m research.bobbin.relay.bobbin_relay_pages 01 0000 0001 --flip 1 --scan
python3 -m unittest tests.python.bobbin.test_bobbin_relay_pages
lake build Rule30.BobbinRelayPageDelay
```

The [native replay](bobbin_relay_pages.py) compiles both pages first.
It then places the two isolated selector operands into the packet.
`--scan` checks every vertical window and the return to the
period-101 trace. `--flip-head` toggles the original generated AND
and `--flip k` toggles the address after k letters. The optional
compressed source replay runs only the selected target. Lean handles
the alignment with the much larger dispatcher.
