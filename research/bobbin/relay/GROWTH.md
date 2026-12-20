# How a moving counter keeps one bit

One test uses **28 ordinary Rule 30 ticks per return**. A second test
makes the count grow at two different rates on the same repeating
background. The rates differ because of one bit at initialization.
The count in both tests is encoded in a vertical sequence of carries.
Locating the end of that sequence is still external work.

## Read a vertical sequence

Ray i at tick t means physical site t−i. All sites to the right of
zero start blank. In these coordinates a forward tick sends x to y
by the formula below, with negative indices treated as zero.

```text
y[i] = x[i] XOR (x[i−1] OR x[i−2])
```

Solve for x in increasing index order to undo a tick. Each scan
needs only the last two bits already recovered. At the cut just
before ray n, record 2 if x[n−1] is high, 1 if only x[n−2] is high,
and 0 otherwise. Repeat the inverse scan and record one trit each
time. The following sequences store a count and a bit.

```text
U   = 020212121210212
M₀  = 222102210202002
M₁  = 222102210202000

count 0, bit 0          M₀
count 2, bit 1      U U M₁
```

The two markers share their first fourteen trits. The first trit
of either marker is 2 and the first of U is 0. This gives a zero
test. A final trit of 2 represents bit zero. The test for the bit
therefore reads a complemented raw value.

## Ordinary forward growth

Start with a 44-cell header, a 42-cell word, then a repeating
630-cell left exterior. Two headers differ only at site −28.
There is one extra 0 before the first pulse. At the cut n = 44+42k
on the row at tick 28k, Lean proves the following for **every k**.

* The profile begins with 0, then exactly 2k copies of U, then the
  marker. The bit alternates, starting at the header choice.
* The tape starting at n is exactly the original 42-cell word and
  repeating material. A fresh step needs no intervention.

The 42-cell word guarantees 28 trits for the new row. Scanning
through it contributes two more. Together those 30 trits make two
new copies of U. This works at any incoming count. The fixed point
of the tape transformation is checked over one whole period and the
56 sites that could depend on the boundary.

[Forward cone](../../../Rule30/BobbinRelayRailFifteenGrowthCone.lean) ·
[Count and marker](../../../Rule30/BobbinRelayRailFifteenGrowthFlip.lean) ·
[Periodic background](../../../Rule30/BobbinRelayRailFifteenGrowthPeriod.lean)

A different installation can end this process after k ≥ 3 returns
and use the current bit to increment a second representation of the
count. The destination profile is present after 28k−77 ticks.
Starting with a generated zero comparison instead of a header gives
28k−80 ticks. The earlier comparison clears the original count.
The cut for the exit is set at initialization.

[Exit and computed input](../../../Rule30/BobbinRelayRailFifteenGrowthExit.lean) ·
[Single-cell diagnostic](../../../Rule30/BobbinRelayRailFifteenGrowthRead.lean)

## Two rates selected by one cell

A 37-cell header differs at site −23. This time repeat the same
1,547-cell record to the left in both runs. No leading 0 is needed.
The table shows the register after each part of a single record.

| Part | Starting bit 0 | Starting bit 1 |
| --- | --- | --- |
| Before the record | count i, bit 0 | count i, bit 1 |
| After 917 cells | i+7, bit 1 | i+6, bit 0 |
| After 630 more cells | i+9, bit 0 | i+8, bit 1 |

The first part contains an 833-cell operation and two 42-cell
adjustments. The second part contains fifteen 42-cell adjustments.
It adds two pulses and flips the bit back. Repetition gives 9k
versus 8k after k records. These are **spatial records**. The
1,547 sites do not denote a time interval.

At cut n = 37+1547k, compare with 8k. For every positive k, at
time t = 2ⁿ−(120k+1) a single raw bit at site t−(n−1) gives
the initial bit. Those dates strictly increase. The locations move
and the dates grow exponentially. This does not provide a stationary
halt detector.

[Conditional addition](../../../Rule30/BobbinRelayRailFifteenGrowthConditional.lean) ·
[Two rates and the shared probe](../../../Rule30/BobbinRelayRailFifteenGrowthDiverge.lean)

## Turning the bit into a controller

Five 917-cell operations form a single 4,585-cell command. For
each value of the bit choose the next bit and one of three count
changes. The two independent choices give 6 × 6 = 36 possible
tables. Every command adds 30, 31 or 32 pulses, then spends 31.
The result is decrement, hold or increment. A decrement at zero is
outside the theorem. A [104-cell reset](RESET.md) can write the
result of a zero test into the next bit and clear the count.

[Run the 36 tables](FIFTEEN_MACHINE.md) ·
[Compiler](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipCompile.lean) ·
[Command](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipTable.lean) ·
[Program](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipTape.lean) ·
[Reset](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipReset.lean)

## Replay both tests

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_growth 8
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_growth
```

The first group of columns comes from ordinary forward evolution,
followed by profile decoding. The second uses a bit-parallel inverse
scan to evaluate the large observation dates. The tests compare an
independent scan with the two-rate calculation. The Lean proofs
cover all counts and return numbers.
