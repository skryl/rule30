# A three-bit countdown with a stationary zero alarm

On the [two-bit counter](../wake_count/README.md) input, a third
digit emerges 842,351 columns east of the second. Together the
three raw bits count down modulo eight every five ticks. One
additional raw cell reports zero. A fixed 100-cell window can
detect the first zero of a particular group of eight turns.

The countdown repeats forever. A comparison run that omits just
one generated borrow changes every later upper digit after a
short transient. It moves the first alarm by **twenty ticks**.
The ordinary run has no intervention and no reader-controlled
updates. This is bounded arithmetic on a row with unbounded clock
periods. The higher periods have no proved role in executing a
program. The zero report is not a machine halt.

## Input and result

Set `D = 16,847,632 + 40n` for any nonnegative integer `n`.
On the background `11100000` repeated starting at site zero, put
literal bits B and C at `D+5` and `D+12`. Set `D+3` and `D+19`
to one and `D+17` to zero. These are all the changes in the
standard input. In fact the theorem allows **any** continuation
east of `D+114`.

A moving column `j` means the actual site `D+j−t` at tick `t`.
Write `Q = B + 2C` and `H = 610 + 5Q`. The free phase E is the
complement of the cell in column 842463 at tick `H + 16,846,960`.
Rule 30 itself generates this bit. The theorem works for either
phase. It does not assume a value of E or give an independent
third input bit.

At `t = 16,847,656 + 5m`, for every `m ≥ 0`, read columns 91,
114 and 842465 as a binary number, least significant first.
The value is `Q + 4E − m` modulo eight. Four ticks before each
sample, column 842461 is high precisely when both lower bits of
the sample are zero. The new upper bit is the old upper bit XOR
that physical borrow. At `t+1`, column 842466 is high precisely
when all three bits at `t` were zero.

The stationary test runs on every row. For any of the eight
values `i = −41, −46, …, −76`, require the word
`10010001101001011101111` on sites `i−22` through `i` and a one
at `i+42`. Through tick `17,690,132 + 40n` the word appears
twice. Only one of the two corresponding flags is high. The
first report is

```
17,690,097 + 40n + 5(B + 2C + 4E)
```

The test has no time input, moving parts or memory. The proof
does not exclude unrelated later reports.

## Replay

```sh
python3 -m research penta_toll_swift_wake_third --check
python3 -m research penta_toll_swift_wake_third --change --delay 10
python3 -m research penta_toll_swift_wake_third --hex
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_third.py' -v
```

The fast Python replay shows both possible phases for each pair
of inputs. It settles the lower pair directly, then uses the
proved circular words as boundary values for a short strip of
Rule 30. The `--check` option walks the entire column interval
in reverse, verifies that each forward step has a reset, and
checks every possible marker ending and phase. The `--hex`
option regenerates the two constants in the Lean proof.

### Measuring the upper digit

The optional [C++ replay](verify.cpp) starts from the literal
seed. It computes 1,200,050 consecutive full prefix updates and
compares every stored bit 40 ticks apart. The moving recurrence
uses no cell east of its output column. Exact equality lets the
replay reuse those 40 snapshots through the last candidate date.
It checks every stationary candidate, including the comparison
with one suppressed borrow.

```sh
g++ -std=c++17 -O3 -march=native research/penta_toll_swift/wake_third/verify.cpp -o /tmp/rule30-third
/tmp/rule30-third > /tmp/rule30-third.log
python3 -m research penta_toll_swift_wake_third --from-run /tmp/rule30-third.log
/tmp/rule30-third 151 > /tmp/rule30-third-patch.log
python3 -m research penta_toll_swift_wake_third --from-run /tmp/rule30-third-patch.log
```

The first run gives the following measurements at `n = 0`.
These particular E values are empirical checks outside Lean.
The proof covers all reported times once the phase is specified.

| B | C | E | Eight raw states | First report | Suppressed borrow |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 7 6 5 4 3 2 1 | 17,690,097 | 17,690,117 |
| 1 | 0 | 0 | 1 0 7 6 5 4 3 2 | 17,690,102 | 17,690,122 |
| 0 | 1 | 0 | 2 1 0 7 6 5 4 3 | 17,690,107 | 17,690,127 |
| 1 | 1 | 1 | 7 6 5 4 3 2 1 0 | 17,690,132 | 17,690,112 |

The extra argument 151 reverses the initial bit at `D+151`.
In these four additional runs E is always zero. Thus the
agreement E = B AND C for the standard seed does not extend to
arbitrary eastern continuations. A numerical coincidence with
that truth table alone would not establish a causal wire from
the earlier half-adder.

## Lean proof map

- [Bit operations](../../../Rule30/PentaTollSwiftWakeThirdPacked.lean),
  [physical block composition](../../../Rule30/PentaTollSwiftWakeThirdBlocks.lean)
  and [certificate](../../../Rule30/PentaTollSwiftWakeThirdCertificate.lean)
  verify all 842,348 steps in 167 parallel blocks of 5,044. No
  native computation axiom is used. A reset in each nonzero
  twenty-bit column forces the next one in at most twenty ticks.
- [Source](../../../Rule30/PentaTollSwiftWakeThirdSource.lean)
  and [phase](../../../Rule30/PentaTollSwiftWakeThirdPhase.lean)
  locate the zero separator at column 842462. Its neighbor
  integrates a repeating word of odd parity. The phase flips
  every twenty ticks. The next cells lock high, copy the
  complement, and apply NOR.
- [Local gates](../../../Rule30/PentaTollSwiftWakeThirdValue.lean)
  and [digits](../../../Rule30/PentaTollSwiftWakeThirdDigit.lean)
  verify the borrow, the decrement, the zero flag and the
  recurrence of every value at arbitrarily late dates.
- [Word matching](../../../Rule30/PentaTollSwiftWakeThirdMatch.lean),
  [scan](../../../Rule30/PentaTollSwiftWakeThirdScan.lean) and
  [window](../../../Rule30/PentaTollSwiftWakeThirdWindow.lean)
  check spatial uniqueness across all settled columns through
  842461, all twenty phases and every block boundary.
- [Station](../../../Rule30/PentaTollSwiftWakeThirdStation.lean)
  and [alarm](../../../Rule30/PentaTollSwiftWakeThirdAlarm.lean)
  exclude earlier reports using the periodic background before
  settlement and the checked spatial word afterwards.
- [Borrow](../../../Rule30/PentaTollSwiftWakeThirdBorrow.lean),
  [toggle](../../../Rule30/PentaTollSwiftWakeThirdToggle.lean),
  [timing](../../../Rule30/PentaTollSwiftWakeThirdShift.lean)
  and [isolated comparison](../../../Rule30/PentaTollSwiftWakeThirdCausal.lean)
  cover each of the first `21,061 + n` eligible 4-to-3 borrows
  from the settled cycle. Suppress one such bit at column
  842461. After seven ticks the entire prefix through 842462 is
  restored and the next column stays opposite. The first report
  shifts by twenty ticks and the old report date is silent.
- [Combined result](../../../Rule30/PentaTollSwiftWakeThirdResult.lean)
  gives the input-independent sampling times, the ordinary
  physical sites, the repeating counter, a bank of unbounded
  periods on the same row, and the stationary first report.
