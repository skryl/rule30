# A stored half-adder that changes arbitrarily distant writes

The [parallel gate array](../wake_ruler/README.md) also feeds an
unbounded sequence of physical counter digits on its western side.
When the last target starts at zero, one pair of operands writes a
carry. With the next target to its east also zero, or absent, the
same pair stores a half-adder result. Every eight ticks, copies of
the two answer bits meet at a Rule 30 gate that tests whether the
sum is nonzero. A different two-bit result causes fresh writes at
**every higher level**.

## Replay

```sh
python3 -m research penta_toll_swift_wake_split
python3 -m research penta_toll_swift_wake_split 010
python3 -m research penta_toll_swift_wake_split 001 100
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_split.py' -v
```

Each triple is an ABC gate in order from east to west. The last
one must have C low. The second example adds 0 and 1. In the
third, the neighboring C input masks the low answer bit.

## Which bits return?

On the original row, take the westernmost black cell as origin.
Ray j means site j−t relative to this origin at tick t. The
westernmost packet starts with the literal bits 1,A,B,0 when
read eastward. On ray 3 the first tick writes A XOR B. Tick 2
writes A AND B. Every later tick complements this stored carry.

Let D denote the C input of the immediate eastern neighbor, or
zero if absent. At every tick `t = 36 + 8n` the following
readings hold for **all finite gate lists**.

| Ray | Raw value at t |
| --- | --- |
| 3 and 27 | Carry K = A AND B |
| 28 | Zero |
| 29 | Low bit S = (A XOR B) AND NOT (D AND A) |

The next update on ray 29 takes K XOR S. These two bits cannot
both be high, so this update is the nonzero predicate of the
stored two-bit number. One further update gives the zero predicate.
For D = 0 the number is exactly A+B. No counter phase decoder,
additional writes or precomputed answer bits are needed.

See [the carry orbit](../../../Rule30/PentaTollSwiftWakeSplit.lean),
[the closed thirty-cell region](../../../Rule30/PentaTollSwiftWakeSplitPrefix.lean),
[the finite calculation and recurrence](../../../Rule30/PentaTollSwiftWakeSplitTable.lean)
and [the arithmetic and next two updates](../../../Rule30/PentaTollSwiftWakeSplitAdder.lean).
The kernel checks all four operand settings and all nine options for
each of the next two packets, including an absent packet. At tick 36
only three distinct thirty-cell words remain.

## Transfer into further digits

The carry itself is the digit with delay 1. Ray 29 is the digit
with delay 4. If the carries differ in two runs, all higher digits
receive different writes. If only S differs, the complete earlier
region has already agreed by tick 36 and ray 29 stays opposite.
Now every digit with delay 8, 16, 32 and so on receives different
writes. This comparison pairs the actual digits even if their
physical addresses differ.

A fresh write means the old target bits agree, the two middle
inputs are zero, the driving bits differ and the new target bits
differ. Once both digits have settled this happens within every
half-period. The same write recurs one half-period later at the
opposite target value. The default replay exhibits this at ray 400
on ticks 1,026 and 1,030 for the two inputs `010` and `110`.

With B high, changing A changes only one sum cell in the entire
first row. On these two ordinary orbits, the continuous detector of
the original array differs at exactly one date. Simultaneously the
sum difference causes writes arbitrarily far outside the original
packet support in the western frame. See
[the carry transfer](../../../Rule30/PentaTollSwiftWakeSplitSpread.lean),
[the two-bit transfer](../../../Rule30/PentaTollSwiftWakeSplitStored.lean),
[the distance and alarm bounds](../../../Rule30/PentaTollSwiftWakeSplitReach.lean)
and the general [control comparison](../../../Rule30/CounterSpreadDigit.lean).

## How far apart are the first taps?

The following is a **numerical check**. For each of the four
one-packet inputs, the delays 1, 2, 4, 8 and 16 give rays
3, 8, 29, 400 and 87,867. No change of address was observed at
these levels. The delay-16 replay checks the full prefix return
32 ticks later and the precise first difference at the half-period.

```sh
python3 -m research penta_toll_swift_wake_split 000 --delay-16
c++ -O3 -std=c++20 research/penta_toll_swift/wake_split/next_separator.cpp -o /tmp/rule30-separator
/tmp/rule30-separator 3476041935
```

The number in the final command is the measured 32-bit trace at
ray 87,867 for input `000` starting at tick 120,000, earliest bit
first in the low positions. The other three inputs give rotations.
With two adjacent periodic traces a,b and b nonzero, the next
trace is forced. At a tick with b high, its update forgets its
previous value. The [continuation](next_separator.cpp) solves the
32 simultaneous Boolean equations at each ray and checks every
solution against Rule 30. This computes eventual traces without
estimating their transient durations.

The first zero encountered beyond ray 87,867 is at ray
1,420,878,968. Its predecessor has trace 3,672,339,194 of weight
20. This even weight permits either of two complementary phases
at the next ray. The calculation stops there. It does not locate
the delay-32 tap or select its phase.

## Scope

This establishes physical propagation of an arithmetic result to
arbitrarily high stored digits. The fresh writes compare two runs.
They are not a single-orbit halting alarm. The proven detector
still recognizes the input array's gate outputs. There is no
instruction mechanism here that can select and reuse an arbitrary
high digit as the next operand of a universal program.
