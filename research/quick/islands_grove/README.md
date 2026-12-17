# Generated tests after many complete rewrites

One ten-phase cyclic tag system copies a list through any odd number
of generations. A phase shift then converts that list into a sequence
of writes and tests. Each test writes an actual one to the back of
the queue. When it reaches the front, its phase depends on all the
earlier writes.

On the Rule 30 side, watch **00001 at sites 1 through 5 every tick**.
It reports once per marked command. The evolving bit at sites 7 and
9 decides which tests report. The same alarm works for every depth,
list length and choice of data, including a literal empty input.

[QuickIslandsGrovePorts](../../../Rule30/QuickIslandsGrovePorts.lean) imports
the proofs in `Rule30.Quick.Islands.Grove`. Both layouts from
[Islands](../islands/README.md) work. The `compact` layout gives shorter
delays. The `apart` layout isolates every binary operand in a
disjoint initial patch with a literal cell.

## One use as a stream comparator

Take any two equal-length bit strings. For each pair, in order,
install a toggle for every one and an idle for every zero, followed
by a test. The first unequal pair gives the first alarm. Equal
strings keep the detector silent forever. After the first alarm,
the detector continues to report every test for which an odd
number of pairs have differed so far.

Two ones perform two real writes and the following test fails if the
earlier pairs have all matched. Thus any number of enabled misses
can precede the first successful test. The trial positions depend on
the depth and length alone. Altering either bit in a pair changes
one routed operand. A single additional write reverses the decisions
of all later tests.

For example, depth 1 and strings `111` and `101` produce the list
`11T10T11T`. The queue copies all nine flags through three whole
generations. It reaches the payload at command 895.

| Pair | Source command | Phase of generated one | Compact test tick | Ordinary alarm | Edited alarm |
| --- | ---: | ---: | ---: | --- | --- |
| 11 | 914 | 4 | 15,197 | No | Yes |
| 10 | 929 | 9 | 18,077 | Yes | No |
| 11 | 949 | 9 | 20,957 | Yes | No |

The edited run inverts site 7 at tick 13,020, sixty ticks into the
first write. The proof covers any such edit after a write, including
one that writes an unchanged bit. Every remaining enabled test
reverses. All other ticks stay silent. The ordinary run has no edits.

You can see all three answers in [one stationary column](../islands_signal/README.md).
Site 1 reads `111000`, `111001`, `111001` ending on ticks
15198, 18078, 20958. The edit changes exactly the last bit of each
message and leaves every other sample in this column alone.
[Signal.compare_pairs](../../../Rule30/QuickIslandsSignalGrove.lean) proves
that every six-bit message gives the running mismatch parity for
the corresponding pair. The five-bit prefix announces an actual
test even when the answer is zero.

```sh
python3 -m research quick_islands_grove 1 111 101 --flip 0
python3 -m research quick_islands_grove 0 11T --flip 1
python3 -m research quick_islands_grove 3 011T01TT10T --source-only
python3 -m unittest discover -s tests -p test_quick_islands_grove.py
```

The reference queue performs literal FIFO steps and checks its
contents after each complete generation. The replay evolves a compact
Rule 30 row through the finite control list and an extra idle interval,
checking the five-cell predicate every tick. The unbounded claims
come from Lean.

## The cyclic tag system

Let H be `10000`. The ten-bit single-one words F1, FT and F0 have
their ones at offsets 1, 2 and 3 respectively, counting from zero.
A zero at the head appends nothing. On a one use this table.

| Phase | Appendant |
| ---: | --- |
| 0 | H H H |
| 1 | F1 |
| 2 | FT |
| 3 | F0 |
| 4, 5 | Empty |
| 6 | 00000 |
| 7 | 0000000001 |
| 8, 9 | Empty |

The mark is a **one at phase 9**. Except for the literal empty tape,
the input family is H repeated `2·4^d` times followed by any finite
list of F1, FT and F0. The initial phase is zero.

* In an aligned pass, each pair of stems writes three stems and each
  flag writes a copy of itself. After `2d+1` whole passes the stem
  count is `3^(2d+1) = 4f+3`.
* The odd stem count moves the flags to phase five. Each F1 emits
  five zeros, each FT emits nine zeros and a one, and F0 emits
  nothing. Processing the new stems puts a stock of `9f+9` stems
  behind those writes.
* At the start of the payload the phase is five. A test preceded
  by L output symbols has its one at offset L+9. It is marked
  exactly when L is 5 modulo 10. Neither phase 4 nor phase 9
  appends anything. After all the tests, each ten additional source
  steps grow the remaining stock by one stem forever.

## Encoding and scope

The installer recovers the depth and flags from the tag tape itself.
It routes each flag to one four-bit block, `1000` for toggle,
`0100` for test and `0000` for idle. Two silent toggles separated
by d idle blocks record the depth at the end. Padding of
`floor(ready/960)+1` idle blocks gives enough time to place every
earlier source command, where ready is the command count through the
start of the payload. This count uses only d and the list length.
No test result is used for installation.

This is an encoding of the specified input family. It factors the
copied generations into a delay and implements their resulting
parity computation in the stationary register. The proof does not
identify literal Rule 30 tape copies during that delay. A separate
strictly increasing clock matches every source row, even after
a report. Neither the installer nor the detector reads that clock.
The number of trials is finite on any given input and unbounded
across the family. General cyclic tag programs and arbitrary binary
tapes of this ten-phase system remain outside the result.

| Lean result | What it checks |
| --- | --- |
| `copied`, `setup`, `after`, `productive` | Complete source generations, shifted writes and indefinite growth |
| `classified`, `observe`, `exact` | All source marks, all physical reports and their correspondence |
| `sim`, `initial`, `initial_empty`, `functional`, `certificate` | One full-row simulation for all depths with a uniform encoding |
| `inputs`, `held`, `retained`, `enabled`, `diagnostic` | Incoming bits, physical register, successful and failed tests, one-cell reversal |
| `consulted`, `stream`, `same_dates`, `first`, `constant` | Every pair is read, fixed trial schedule, first mismatch and permanent silence |
| `site`, `piece_order`, `stable`, `confined` | Independent binary input patches in the separated layout |
