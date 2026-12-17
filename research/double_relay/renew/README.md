# Two generated digits choose another round or an empty queue

Use any two equal-length binary words D and M, including the empty
word. Pick a function f that sends each of 00, 01, 10 and 11 either
to a pair of bits or to the empty word. All **625** tables work.
Each defines an ordinary cyclic tag program with M. D appears in
the initial queue. One Rule 30 program works for all four initial
pairs, with the initial rows identical outside sites −2 through 31.

At site **−500** read the [Badge](../badge/README.md) pattern at
every tick. The only reports are the actual head or empty at step i,
on tick 19698i + 19201. The reader gets no program, input, period,
phase or instruction counter. The [column proof](../../../Rule30/DoubleRelayRenewColumn.lean)
establishes the equivalence for every tick, including before the first
report and after exhaustion. An empty report occurs iff the ordinary
source halts.

## How the ordinary program chooses

Write R(c) for c followed by its complement. Start on
**R(a) R(b) D 1**. Let r be the common length of D and M and P = r + 14.
Each nonempty round takes P deletions.

1. The appendants 1, 0, 1, 0 turn the two rails into separate
   singletons. The new queue is **D 1 a b**. Every older digit is
   still ahead of the two new digits.
2. Use r empty appendants and then 1. The queue is now **a b 1**.
   Use 0, 0010 and 1. The two generated bits determine which of
   the first two appendants are issued.
3. Six more rules consume the payload below. A high at offset 2 or 3
   issues nothing. Each of the four remaining offsets has a high on
   exactly one input. At that offset i issue 5 − i zeros followed by
   the refill word for that input.

| Generated pair | Payload | Last high offset | Zeros before refill |
| --- | --- | ---: | ---: |
| 00 | 1 | 0 | 5 |
| 10 | 01 | 1 | 4 |
| 01 | 00101 | 4 | 1 |
| 11 | 000101 | 5 | 0 |

When f(a,b) = (c,d), the refill word is **R(c) R(d) M 1**.
When f(a,b) is empty the refill word is empty. Padding runs out
precisely at the next boundary. The [step proof](../../../Rule30/DoubleRelayRenew.lean)
and [iteration proof](../../../Rule30/DoubleRelayRenewReach.lean) check all
intermediate queues, including the zeros before a drain. The first
empty step is kP exactly when the k-th iterate first becomes empty.

The [physical compiler](../../../Rule30/DoubleRelayRenewBook.lean) uses the
four possible live pairs and an empty state. It builds every command
from the local rule, position and older words. After the first P
commands the same P-command block repeats. The initial installation
has periodic exteriors, and no observer supplies later commands.
Site **−300** at tick 19698i + 659 is low exactly when the queue at
step i is empty. This independent [raw check](../../../Rule30/DoubleRelayRenewPin.lean)
does require a date. The alarm uses only −500.

## One-cell tests

Take f(11) = 11 and all other outputs empty. Input 11 refills forever.
Each other pair empties at step P. On separate copies change just
one cell, then let Rule 30 run normally. Round numbers k start at zero.

| Copy | Site | Tick | Result |
| --- | ---: | --- | --- |
| 11, clear a | −301 | 19698(kP + 4) + 663 | First empty at step (k + 1)P |
| 11, clear b | −301 | 19698(kP + 5) + 663 | First empty at step (k + 1)P |
| 11, stop on return | −303 | 19698kP + 659 | First empty at step kP |
| Any other pair, restore on first drain | −303 | 19698P + 659 | No empty report ever |

The first two edits are [after both singleton writes](../../../Rule30/DoubleRelayRenewCancel.lean).
The older digits and sentinel are unchanged. The first edit produces the
subsequent head stream for 01 and the second for 10. The last two edits
test [both directions of the occupancy change](../../../Rule30/DoubleRelayRenewRelease.lean).
At the edit tick the independent sample at −300 still describes the old
row. The later column report reflects the new choice. The [join proof](../../../Rule30/DoubleRelayBadgeJoin.lean)
also accounts for every observation window crossing the edit.

For D = 1, M = 0, the first seventeen reports on 11 read
`10101111100010110`. Clearing a in round zero gives
`101011011001010--`. Clearing b gives `101011101010000--`.
Both first report empty at tick **314671**. A dash means empty.

```sh
make orbit_fast preload_fast
python3 -m research double_relay_renew 1 0
python3 -m research double_relay_renew 1 0 --edit A
python3 -m research double_relay_renew 1 0 --pair 01 --edit occupancy --round 1
RENEW_FULL=1 python3 -m unittest tests.python.double_relay.test_double_relay_renew
```

The [tests](../../../tests/python/double_relay/test_double_relay_renew.py) check all 625 route tables
at the command level and replay selected full columns from Rule 30.
The Python examples install finite prefixes. The Lean proof has no
time bound. The number of older digits can be arbitrarily large, but
their values are known to the installer. Only two generated digits
remain independently variable at once. A general cyclic tag queue
still needs unbounded live storage.
