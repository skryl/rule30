# Repeated binary addition with a fixed spatial alarm

Two independent input bits enter the first two moving digits of a
[growing Rule 30 register](../wake_ring/README.md). Every twenty
ticks a local half-adder adds them again. Its generated sum helps
compute the carry. A stationary alarm reads ten fixed cells on one
row. Its first report has delay **B + C** from a common reference
for all four inputs.

This is a recurring operation on two digits. The same runs have
unbounded register depth, but the program does not yet select and
rewrite arbitrary digits. The alarm tests arithmetic. All four
inputs eventually report, so this example does not test halting.

## Replay

```sh
python3 -m research penta_toll_swift_wake_adder --details --echo
python3 -m research penta_toll_swift_wake_adder --delay 12
python3 -m research penta_toll_swift_wake_adder --stored 611 --reverse-sum
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_adder.py' -v
```

Choose `n ≥ 0` and put `D = 648 + 40n`. The background repeats
`11100000` in both directions from site 0. Write B at `D+5`, C at
`D+12`, a one at `D+3` and `D+19`, and a zero at `D+17`. These
five positions are the entire patch. The ordinary row then runs
without further writes.

## From stored bits to the first report

Let `T = 763 + 40n`, `S = B XOR C` and `K = B AND C`. The same
sites work for every delay and all four inputs.

| Tick | Raw observation |
| --- | --- |
| T−13 | Site 12 contains C |
| T−3 | Site −21 contains B and sites 0 through 2 contain `B, 0, NOT C` |
| T−2 | Site 1 contains `NOT S` |
| T−1 | Sites 1 through 3 contain `1, S, NOT C` |
| T | Sites 1 and 2 contain S and K side by side |
| T+1 | Site −2 contains `NOT S` |

The last triple yields `NOT (S OR NOT C) = B AND C` by the Rule 30
update. The arithmetic result is present before the detector tests it.

The alarm reads sites −35 through −29 from left to right and tests
the following three cases. It is quiet on every other word. It has
no clock and stores no previous samples.

| Seven-cell word | Additional test | First appearance of this word |
| --- | --- | --- |
| `1101110` | Sites 1 and 2 are both zero | T |
| `1001001` | Site −2 is zero | T+1 |
| `1111111` | Always report | T+2 |

| B | C | S | K | First report | With `n = 0` |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | T | 763 |
| 0 | 1 | 1 | 0 | T+1 | 764 |
| 1 | 0 | 1 | 0 | T+1 | 764 |
| 1 | 1 | 0 | 1 | T+2 | 765 |

The timing guarantee concerns the first report. All inputs report
on the third word, so a listener that misses earlier reports cannot
infer the answer from that pulse alone.

## How to check the dependence

- `--stored s` reverses one stored digit at site `T−1−s` on tick `s`
  for any `611 ≤ s ≤ T−4`. The first report changes to `T+B+(1−C)`.
- `--reverse-sum` reverses the generated complemented sum at site 1
  on tick `T−2`. The first report changes to `T+(1−B)+C`.
- With both changes, the answer bits and first delay are those of
  `(1−B)+(1−C)`. The seven-cell markers stay unchanged in all cases.

These are separate comparison runs. Neither reversal is part of the
ordinary computation.

## What repeats

Label a moving cell `j = site + tick − D`. From tick 610 the entire
prefix through ray 113 repeats every ten ticks. Ray 114 complements
after ten ticks and the prefix through 117 repeats after twenty.
For each `t = 620 + 20k`, the arithmetic operation begins at physical
site `D+112−t`. The left-moving operation passes the stationary
receiver once, at `t = T−3`.

The optional `--echo` check uses a **separate placement** of the
same patch at `D = 168`. At tick 643 sites −359 and −358 contain S
and K. At tick 993 the comparisons of 0 with −8 and −1 with −9 read
K and S respectively. Independently reversing either or both output
bits at tick 643 reverses exactly the corresponding channels. This
is a later sample on that placement, with no first-report claim.

## Proof map

- [Literal input and unbounded clocks](../../../Rule30/PentaTollSwiftWakeAdder.lean),
  [periodic prefixes](../../../Rule30/PentaTollSwiftWakeAdderPhase.lean)
  and [stored digits](../../../Rule30/PentaTollSwiftWakeAdderTrace.lean)
- [Single-cell comparisons](../../../Rule30/PentaTollSwiftWakeAdderChange.lean)
  and [the local sum and carry](../../../Rule30/PentaTollSwiftWakeAdderUse.lean)
- [Spatial marker](../../../Rule30/PentaTollSwiftWakeAdderMark.lean),
  [stationary sites](../../../Rule30/PentaTollSwiftWakeAdderBoard.lean)
  and [first-report theorem](../../../Rule30/PentaTollSwiftWakeAdderAlarm.lean)
- [Every repetition in physical coordinates](../../../Rule30/PentaTollSwiftWakeAdderResult.lean)
  and [the separate two-channel return](../../../Rule30/PentaTollSwiftWakeAdderEcho.lean)
