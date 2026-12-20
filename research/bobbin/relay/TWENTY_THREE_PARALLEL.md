# Three-input logic on a growing prefix of the array

Each 372-cell tile stores two independent bits a and b. One common
clock setting s supplies a third bit across the array. At a sequence
of synchronization dates, all tiles through a growing index n expose
all 256 three-input Boolean truth tables over 14 ticks. The array
also adds the three bits and reuses the resulting sum and carry
in two further physical updates.

These are scheduled observations of a moving region. The choice of
truth table determines which cell to read and when. The operations
within a tile run in ordinary Rule 30 with no intermediate edits.
Sending a computed carry into the next tile, assembling arbitrary
programs and detecting their termination remain open.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_parallel 0011 0101
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three*.py'
```

The waiting times are enormous. For four tiles and k = 0 the date
has 1722 binary digits. The replay uses the proved phase reduction
to check the relevant cells directly at ticks 0 through 17 or 2
through 19 on the actual input. It does **not** simulate all the
intervening ticks. The tests cover every truth table and all eight
inputs. They separately check the effects of diagnostic edits.

## Four tile words and one clock setting

[Parallel.transition](../../../Rule30/BobbinRelayRailTwentyThreeParallel.lean)
checks four different initial words. Setting a chooses between two
placements of the hidden segment, 26 cells apart. Setting b chooses
its phase. Every 23 ticks b flips and a stays put. Each tile sends
the same clock on every tick regardless of either operand.

With s = 0 use the intact eastern clock. With s = 1 install the
[finite converter](TWENTY_THREE_RESET.md) starting at site 299k+214.
The arrays have common periodic backgrounds. The selector is a
finite patch, and each pair of operands is a whole tile code.

For any n ≥ 0 put

```text
h = 11(28k + 34n + 54)
T = 2 + 44 × 2^h
```

This T is divisible by 46. With s = 0, every tile has its original
value at T in the moving frame. With s = 1, the periods of all rays
in tiles 0 through n divide 2^h, so those cells have their tick-2
values at T. The first 22 ticks of the intact clock are protected
from the distant converter. [Parallel.sample and later](../../../Rule30/BobbinRelayRailTwentyThreeParallelRun.lean)
synchronize all tiles in the prefix and establish strictly increasing,
disjoint read windows. The initial row is independent of n.

At tick t, offset j in tile i means ordinary site t−372i−1−j.
[Parallel.compute](../../../Rule30/BobbinRelayRailTwentyThreeParallelTable.lean)
checks 256 addresses. A truth table is an eight-bit number with
entry 4s+2a+b indexed from its low bit.

## From addition to a new result

[Parallel.full_adder](../../../Rule30/BobbinRelayRailTwentyThreeParallelAdder.lean)
checks the sum and carry at T+5 from six generated predecessor cells.
A second appearance at T+15 puts the sum next to the carry. Both
then participate in a single Rule 30 update.

| Time | Offset | Raw value |
| --- | --- | --- |
| T+15 | 45 | a AND b |
| T+15 | 46 | Carry of s+a+b |
| T+15 | 47 | Low bit of s+a+b |
| T+16 | 46 | Neither a nor b |
| T+16 | 47 | The three inputs are not all equal |
| T+16 | 48 | Zero |
| T+17 | 48 | NAND of s, a and b |

At offset 47 the next value is the sum XOR (carry OR (a AND b)).
Since a AND b implies a carry, this equals sum XOR carry. At offset
48 the zero is XORed with the OR of the previous two cells. This
produces NAND.

[ParallelRelay](../../../Rule30/BobbinRelayRailTwentyThreeParallelRelay.lean)
checks both updates and their causal dependence. With s = 1, a = 0,
b = 1, separately flipping either the sum or the carry at T+15
changes both the comparison at T+16 and NAND at T+17. Flipping
only the comparison also changes the final NAND.
