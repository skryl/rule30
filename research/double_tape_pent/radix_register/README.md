# A reusable pair of serial inputs at site −256

Every 6566 ticks a stationary Rule 30 circuit generates two pending
digits and consumes them at the **same site, four ticks apart**.
Changing either reading replaces precisely that digit. Changing both
can write any of the four values from any previous value. Both digits
survive arbitrarily many complete returns before a later operation
uses them. The command tape never changes between these tests.

This is also a cyclic tag simulation on the closed language ε, 0, 1,
01. For any nonempty cycle of those appendants the delay may be any
fixed number n of extra returns per step. The detector observes
**site −500 at every tick**. It needs neither n nor the phase.
The unrestricted cyclic tag problem still requires unbounded storage.
The count n measures the storage time of two digits.

## Physical input and return

Number passes from zero and add 6566i to all ticks below for pass i.

| Tick | Site or interval | What happens |
|---:|---:|---|
| 533 | −248 through −241 | One of five input packets |
| 545 | −253, −250 | Pending digits a and b |
| 555 | −256 | Read a, optionally change it to u |
| 559 | −256 | Read b, independently replaceable by v |
| 585 | −272 through −265 | Packet selected by u and v |
| 663 | −308 through −301 | Packet for the selected operation's output |
| 6069 | −500 | The five-way column test completes for that label |
| 6566 | Original station | Reopened with that label and the unused controls |

The first four dense commands are 434756, 308912, 497618, 140453.
At the first input the certified prefix starts at −264. Its width is
17, 13, 17 or 15 for 00, 10, 01 or 11 respectively. Four ticks later
the next certified prefix starts at −260. Its first five or six bits
depend only on u and the unmodified b. Site −256 is precisely its bit
4. Changing that bit to v gives a complete input to the remaining
packet operations. Arbitrary farther eastern sites are permitted.

| Consumed pair uv | Packet number | Neutral hold label | Next pending pair after a hold |
|---|---:|---:|---|
| 00 | 3 | 1 | 00 |
| 01 | 2 | 2 | 01 |
| 10 | 4 | 4 | 10 |
| 11 | 0 | 3 | 11 |

Six commands follow the serial input gate. They use three keys
from the [five-state hardware](../overview/README.md). The neutral
hold uses keys 6, 5, 8. All four held labels are nonzero. Other
instructions preserve the pair using label 0 for 00, swap the
digits, copy v into both slots, replace the pair by (v, u XOR v),
or execute a cyclic tag step. The pair can be edited repeatedly,
on consecutive or nonconsecutive passes.

## Cyclic tag program

An input word enters at label 0, 1, 4 or 2 for ε, 0, 1 or 01.
Each phase consists of n neutral holds followed by its tag action.
Singletons have zero padding. Both ε and 0 produce 00 and the same
successor ε. A tag action takes 10 to the current appendant and 01
to 1. The delay passes use label 1 even for an empty queue. Only
the tag operation can return label 0.

For source step j the completion tick is

`T(j) = 6566 ((n+1) j + n) + 6069`.

The fixed five-way test for label 0 fires at t exactly when
t = T(j) and the source is empty after step j + 1. The equivalence
includes a source that starts empty. Commands depend only on the
cycle and n. For m appendants, writing D = 6566(n+1)m, the bound on
patch length plus western period is 46 + D + 2^(2D). The initial
queue changes only the finite header.

### Delayed one-bit intervention

Take the alternating cycle (01, ε) and start from 1. Each odd
step j begins with a generated 01. The unmodified zero detector
remains quiet forever. Let P = (n+1)j be the first pass of this
step. On that pass a single change at −256 has two distinct effects.

* At 6566P + 555 it turns 01 into 11. This pair survives n returns.
  The ε route on this diagnostic input gives label 1. The first zero
  report is T(j+1), followed by all later tag completions.
* At 6566P + 559 it turns 01 into 00. The held 00 produces no
  premature zero. Its tag action gives label 0, so T(j) and all
  later tag completions report zero.

The 11 case is a hardware intervention outside the ordinary tag
language. With n = 2 and j = 1, the two edit ticks are 20253 and
20257. The respective first zero reports are 58597 and 38899. Raw
replay verifies every tick and every returned label.

## Proof and replay

Import `Rule30.DoubleTapePentRadixRegisterExample`. The names below
are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register`.

* `Released.pending`, `Released.first`, `First.fifo`, `First.serial`,
  `Last.packet`, `Last.send` and `Ready.write` certify the physical
  inputs and return. `actions` and `appendant` give the instruction laws.
* `ready`, `sample`, `control`, `detected` and `unedited` cover
  arbitrary change masks, including the unique ordinary orbit with
  no changes. `waiting`, `survives` and `rewrite` certify retention.
* `Delay.built`, `Delay.budget`, `Delay.unchanged`, `Delay.schedule`,
  `Delay.report` and `Delay.halts` connect the encoding and the raw
  detector to `CTS.next`.
* `once_splice`, `same_head`, `same_last`, `Delay.Demo.generated`,
  `Delay.Demo.silent`, `Delay.Demo.delayed`, `Delay.Demo.visible`,
  `Delay.Demo.head` and `Delay.Demo.tail` cover the alternating
  example and exact one-site changes.

```sh
lake build Rule30.DoubleTapePentRadixRegisterExample
python3 -m unittest discover -s tests -p 'test_double_tape_pent_radix_register.py' -v
python3 -m research double_tape_pent_radix_register
python3 -m research double_tape_pent_radix_register --edit 1 10
python3 -m research double_tape_pent_radix_register --edit 1 01
```

The default replay uses two holds and four tag steps. The edit
arguments give a zero-based tag step and a mask in head, tail order.
The lower-level `replay` accepts a separate instruction and optional
mask per pass. The full column feeds `double_tape_pent_five_read.events`.
The sampled packets and stationary labels provide independent checks.
