# Two counts survive an indefinitely recurring switch

The [debit and second read](TWIN_GATED_BUNDLE_REREAD.md) now drive the
[parity receiver](TWIN_GATED_PARITY.md) on one unedited Rule 30 orbit.
The receiver makes a conditional change at the checkerboard edge. The same
local operation occurs arbitrarily late on a growing word. That word
uniquely determines the two original unbounded counts, the guard operand
and the tick, even if both the date and the address of the word are lost.

The information theorem uses an external inverse decoder. It does not
yet give an autonomous instruction to retrieve either count at a later
switch.

## Physical operation

Choose counts `i,j`, a bit `c` and a common size `N ≥ max(i,j)`. For a
single unbounded family take `N = i+j`. The two stage multiplicities,
preparation parameter and bias are

```text
K = 7N + 50(i+j) + 189j
M = 41(2N−i−j) + 155(N−j)
phase = 23K + 10 + 30M − j
B = 45878N + 634
155K + 189M + 634 = B + i + j
```

The initial row uses the two-count tape with flags false and true,
the above parameters and a guard holding `c`. It has a fixed 51-bit
receiver `0x55f68c349eae1`, from the least significant bit at −908
westward through −958. The western exterior is the stationary
checkerboard with highs at even sites. The last high is at
`11779 + 2932K + 3493M + 407`, followed by zeros. The size is linear.
The receiver and guard need no precomputed parity, test or output.

Let `b = [j ≠ 0]`. On legal debits `i ≥ b`, the front becomes
`k = i − b`. The rear keeps `j`. The guard tests the **changed**
count at tick `824+15B`, site `111+15B`. Two ticks later the XOR
of this zero test and `c` appears one site west. The guard sends
`c` as the front marker. The receiver sees `R = B+62+k` pulses
from tick 28, so its phase is the low bit of the changed count.
Underflow still has the earlier low at tick `808+15B`. No nonnegative
debit interpretation is assigned to this case.

Set `T = 61+30 floor(R/2)`, `A = T−951` and `S = NOR(R mod 2,c)`.
At tick `T`, all sites west of A match the checkerboard, and the
four cells beginning at `A−1` read `00S0`. Rule 30 duplicates S on
the next tick and writes its complement at A on the second tick.
For odd i the [paired theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityReturnSwitch.lean)
gives one common site and date for every j and c at that size.
Then `T = 61+15(B+61+i)` and `S = b AND NOT c`.

At `N = i = 1` the four launches agree on `T = 698671`, `A = 697720`.

| j | c | Changed count | Pulses | Four cells | A two ticks later |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 46575 | 0000 | 1 |
| 0 | 1 | 1 | 46575 | 0000 | 1 |
| 1 | 0 | 0 | 46574 | 0010 | 0 |
| 1 | 1 | 0 | 46574 | 0000 | 1 |

## Recurrence and recovery

Read a word from the first incomplete western `01` pair through the
last high. This convention makes the word intrinsic to the row. Its
next value is precisely the existing strip update. The word eventually
exceeds every finite length. For every bound h there are a tick t and
a site a with `h ≤ t`, `h ≤ a`, `a+h < t` at which the edge reads
`0010`. It reads `0000` two ticks later at that same site. Two more
ticks restore the checkerboard through a. This holds on the **same
orbit** as the debit, including after arbitrarily much further growth.
See [active](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityReturnLive.lean)
and [forever](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityReturnMemory.lean).

The [physical uniqueness theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityReturnPhysical.lean)
compares arbitrary times on two such orbits. For `N = i+j`, equal
normalized words imply equal i, j, c and elapsed times. The same is true
within any fixed square N. This also preserves the legal updated pair
`(i−b,j)` through every later switch. The proof works on either side of
the underflow boundary.

1. At tick 28 the rear inverse trace begins with `J = j+16+4b` pulses.
   After those pulses, eight short certificates for b, c and J mod 2
   locate a marked ancestor. The additional length u lies between 15
   and 35 ticks. Its first ten bits, westmost bit packed low, are
   `0xf1` or `0x171`. The next tick fails the only possible continuation
   of this gate. By inverse propagation the first gate in a backward
   search from tick t is exactly `t+15J+u−28` steps away.
2. The first 16 bits of the ancestor specify the branch, guard and
   phase. They also fix a correction to the length, leaving
   `2932K+3493M`. Equal lengths alone would permit distinct stage counts.
3. A [physical pulse](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityReturnClock.lean)
   at each ray `45+2932v`, `0 ≤ v ≤ K`, is high for sampled indices
   `0 ≤ r < 132v` and low at `132v`. The date from the ancestor is
   `15(23K+30M+116+4b+r)+u`. Distinct candidates of equal length have
   different start dates. The bound `M ≤ 34K` forces the earlier low
   to coincide with a high of the other candidate at a common v. Thus
   the stage counts must agree.
4. In the unbounded family `155K+189M = 45879(i+j)`. In a fixed
   square the bias is known. In either case the sum and K recover j
   and i separately. The depth of the marked ancestor now fixes t.

The inverse search can require unbounded work. It plays no role in
the forward evolution. Recurrence guarantees both local outcomes
indefinitely. It has yet to assign independently chosen arithmetic
operands to subsequent visits or give an intrinsic halting signal.

## Checks

The [native replay](bobbin_relay_rail_twin_gated_parity_return.py)
uses direct Rule 30 samples for the debit, pulses and edge. Its inverse
routine separately recovers the input and date from a normalized word.
The larger run checks all four rows in the table through tick 698767.
These finite checks supplement the Lean proofs.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnPhysical
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_return
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_return --full
```
