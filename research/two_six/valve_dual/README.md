# One raw Rule 30 cell per two-counter decision

A permutation of the base-six symbols puts both register predicates on
separate physical taps at every completed instruction. This works for
arbitrary finite programs and arbitrarily many steps. It adds no sites
to the input. The moving probes, phase synchronization and instruction
sequencing remain external.

| Base-six digit | Stored symbol | Low bit | High bit |
| --- | --- | --- | --- |
| 0 | 4 | 0 | 1 |
| 1 | 3 | 1 | 0 |
| 2 | 0 | 0 | 0 |
| 3 | 5 | 1 | 1 |
| 4 | 2 | 0 | 0 |
| 5 | 1 | 1 | 1 |

The table is in numerical order. The three bits travel low first.
Symbols 6 and 7 retain their roles as control letter and sentinel.
A missing neighbor now contributes symbol 4.

At the first digit of `2^X 3^Y`, low is exactly `X = 0` and high is
exactly `Y > 0`. For DECX the observer reads only the low site.
For DECY it reads only the high site. The fresh sites advance strictly
west in the frame moving east at speed one. No conversion back to a
numerical digit enters the transition.

## Arithmetic

The same 17-site Rule 30 header as in [the original
ALU](../valve_alu/README.md) supplies every output bit. To select a
source symbol wait for the corresponding packet with selector 0.
Each delay in the table counts ticks from that packet. All samples
use position −2 in the moving frame.

| Operation | First packet | Second packet |
| --- | --- | --- |
| Split(d,e) | Source d gives low at 105 | Replace bit 0 of e with low. Read middle at 162 and high at 248 |
| Merge(d,e) | Source e gives middle at 162 and high at 248 | Use bit 0 of d, middle and 0. Read low at 105 |
| Copy(b) | Source b gives high at 9, middle at 52 and low at 316 | None |

The second search starts on the row of the last first-packet sample.
For consecutive coded symbols `a,b,c`, multiplication by 2 uses
Split(a,b), division by 3 uses Split(b,c), multiplication by 3 uses
Merge(b,a), and division by 2 uses Merge(c,b). At most 863 ticks pass
before all three bits are available. The subsequent aligned write can
take much longer.

## Verification

In namespace `Rule30.Two.Six.Valve.Dual`, `arithmetic` verifies the
local table and `computed` verifies the physical samples and delay.
`physical` proves both raw predicates on every reached record,
`addresses` proves fresh tap ordering, and `size` compares key lengths.
`correct` and `equivalent` use a row-only observer recovering the
program through the stationary input port. As with the [moving
observer](../valve_track/README.md), these results need growing storage
and external control. They do not establish an autonomous simulation.

Run the checks with

```sh
lake build Rule30.TwoSixValveDualResult
python -m unittest discover -s tests -p test_two_six_valve_dual.py
python -m research two_six_valve_dual --operation decY --y 1
python -m research two_six_valve_dual --finish --max-rays 28
```

The last command runs a full INCX from zero. Boot accepts at 15,753
and the second record at 810,930,569. Its symbols are 0 and 4,
encoding digits 2 and 0. Both predicate sites are clear, as expected
for X = 1 and Y = 0. The run uses the [event
dividers](../valve_learn/README.md) for alignment.
