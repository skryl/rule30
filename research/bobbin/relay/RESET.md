# Use the zero test as the next control bit

The [36 tables](FIFTEEN_MACHINE.md) can now be mixed with a reset
instruction called `Z`. It writes one if the count is zero and
zero otherwise. **It also clears the count.** After the reset, the
next table uses that generated bit. The observer does not supply it.

## A program that repeats

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_reset
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_reset
```

The default example repeats `0=1+ Z`. The table keeps the bit. On
zero it holds the count, and on one it increments the count. Then
`Z` tests that new count and sends the result to the next table.

| Bit before table | Count after table | Bit written by Z | Count after Z |
| --- | --- | --- | --- |
| 0 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 |

This loop alternates forever. It has only two possible peak counts.
The reset theorem applies to **any** count. For example, with
`0=1+ 0=1+ 0=1+ 0=1+ Z` the two starts test zero and four.
There is no bound on how many tables can precede a test.

## Where the signal goes

A cut separates the data consumed so far from the unread tape.
A ray i denotes site t−i at time t. The 37-cell header stores one
input bit at site −23. The two initial rows agree everywhere else.
The unread tape encodes orders without consulting this bit.

* Six adapter cells translate the first three profile trits. A zero
  count starts with 222. A positive count starts with 020.
* A 16-cell dispatcher writes the actual zero flag at ray n+19,
  where n is the current cut. This takes three inverse scans.
* An 82-cell block converts that choice into the next marker. One
  more scan restores the entire remaining tape. The cut moves 104
  cells in total.

Each 4,585-cell table uses 465 inverse scans. The compiler encodes
the unread material to account for those scans. All legal prefixes
of any program run on one tape. Ultimately repeating programs have
common ultimately repeating exteriors for both inputs.

## What the observation proves

For the example loop, the first written bit is at ray 4,641 and
tick 2⁹³⁷²−468. Each successive ray is 4,689 farther along. For
contact j, starting with zero, the time and site are

```text
t = 2^(9372 + 4689j) − (468 + 469j)
x = t − (4641 + 4689j).
```

The schedule is independent of the input. In a separate diagnostic
copy of the physical row, assign either value at any one of those
sites at its specified tick. The very next contact gives its
complement. The unedited run needs no assignments. The replay
skips the exponential gaps by evaluating the exact inverse scans.

This is a moving observation with an external schedule. It does not
give a fixed local alarm. A conditional branch that **preserves**
the count would be stronger. The reset discards every magnitude
except the distinction between zero and positive.

* [Zero comparison and independent continuation](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipReset.lean)
* [Combined instruction semantics](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipResetOrder.lean)
* [Input compilation](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipResetFeed.lean) and [periodic exteriors](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipResetPeriod.lean)
* [Every legal prefix](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipResetRun.lean)
* [Physical readout and intervention interval](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipResetRead.lean)
* [Repeating loop and causal test at each contact](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipResetLoop.lean)
