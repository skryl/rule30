# A second physical test on a changed count

One receiver now exposes **all n digits of the modified count at
once**, for arbitrary n. Each digit takes one raw bit, with a finite
calibration for its phase. After the earlier [conditional switch](TWIN_GATED_PARITY_HEAD.md)
has fired and repaired, the two low count digits decide whether a
third cell holds or flips. This decision uses no calibration or reader.

[Combined theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankMachine.lean) ·
[Conditional writes](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankAction.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_bank.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_bank.py)

## The physical decision

Let i,j be nonnegative n-bit counts and c a guard bit. As before,
the rear controls the front debit. Write `k = i−[j≠0]`, assuming
this is nonnegative. Take n at least three. Let p,h,u be bits 0,1,2
of k, respectively. T is the first alert of the same 14-cell reader
starting at −951. It still detects p and c without coordinates,
a count or a clock. Its local `0010` switch fires at T, T+3 or T+5.
The pair is repaired by T+9.

Here ray q means site `t−908−q` at tick t. These later values
are actual cells. On each row the three are adjacent.

| Tick | Ray 122 | Ray 123 | Ray 124 |
|---|---|---|---|
| T+16 | p | p XOR h | p XOR u |
| T+17 | NOT p | h | u XOR ((NOT p) AND h) |
| T+19 | NOT p | NOT h | u XOR (p AND NOT h) |

At **T+18** the local rule on ray 124 XORs its old value with
`h OR NOT p`. It holds exactly for `k mod 4 = 1` and flips
otherwise. This tests a new digit even when the earlier parity
and guard are identical. The table and [physical write](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankOutput.lean)
are independent of all higher count digits and the value of c.

The two sites of computation share the generated count. The earlier
switch does not send an instruction to the later one.

## Where the other digits live

Use the [two-count layout](TWIN_GATED_PARITY_RETURN.md) with its
usual blank east and western checkerboard. The western receiver
now occupies 216 sites from −908 through −1123. The low 51 bits
are unchanged. At tick 28 the only alteration to the former
receiver is a block at rays 122 through 131. Read from west to
east, these cells form the inverse gate `1000111100`. The new gate
becomes the outermost defect. The first detector keeps following
the old path inside it. The [path theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankPath.lean)
proves all its relevant observations unchanged.

Let R be the number of 15-tick front pulses. Consider what the
receiver does after r such pulses, through the last pulse. Define
Jₘ as the **first ray** differing from the tick-28 receiver after
2ᵐ pulses. The addresses are fixed independently of the inputs.

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Jₘ | 33 | 123 | 124 | 126 | 127 | 132 | 133 | 135 | 137 |

Lean verifies the first four explicit values and proves existence
and strict increase at **every rank**. The rest of the displayed
addresses are computed examples.

1. A return of the entire receiver after a positive even number
   of pulses would translate the inverse gate east by one cell per
   tick. The [gate theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankGate.lean)
   rewinds it by four cells per tick. Its predecessor would lie
   in the unbroken checkerboard, a contradiction. An odd number
   of pulses changes the far stripe phase. The search for a first
   difference always stops by ray `132+30×2^m`.
2. A common incoming trace preserves a first difference exactly.
   Each new cell equals its old bit XOR a function of the two
   earlier rays. Thus 2ᵐ further pulses restore all rays before
   Jₘ and complement Jₘ. Applying this twice restores Jₘ as well,
   so the [next tap](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankRank.lean)
   is strictly farther west.
3. T is 28 ticks after the pulse train ends. Every tap above
   rank zero is at least 123. Even at T+33 its entire 61-tick
   causal cone remains inside the bank as it stood at the last
   pulse. Consequently the same complement and restoration law
   holds for these digits at each of the 34 dates. Rank zero
   uses p from the local alert.
4. To decode rank m, look up its value for the already recovered
   low m digits. A match means zero and a mismatch means one.
   The [decoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankDecode.lean)
   recovers R modulo 2ⁿ. It is an external finite table per width
   and delay. It needs no inverse dynamics. Its cost and the span
   of the taps need not be small.

The pulse count is `R = B+62+k` with `B = 45878N+634`. The
[size selection](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankSize.lean)
chooses one `2ⁿ ≤ N < 2ⁿ⁺¹` with `2ⁿ` dividing `B+62`.
This choice depends on n alone. All n-bit pairs fit. The
[simultaneous read](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankRead.lean)
therefore recovers k exactly, even after both physical operations.

## Activity during the train

For any m at least one, take any two consecutive complete blocks
of 2ᵐ pulses on this run. At matching ticks the earlier rays agree
and Jₘ differs. During the first block, ray Jₘ−1 must go low at
least once. Otherwise Jₘ would flip on every tick of an even-length
block and return unchanged. At this low and the matching low one
block later, Jₘ controls ray Jₘ+1 directly. One operation holds
the target and the other toggles it. No setup for that rank is
needed beyond the same 216 initial sites.

The number of such blocks is finite on each finite launch. There
is no instruction yet that selects the next two-count operation
from the result, and no source-halting detector.

## Reproduction

The [compact fixture](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityBankCompact.lean)
uses three initial stage records, preparation parameter `7+k`,
`B = 1026`, `i = k+1`, `j = 72−k`. This covers all 64 six-bit
results with both guard values. The rear is correlated with the
front in this smaller fixture. The independent input theorem uses
the size selection above.

The full AVX-512 run checked all 128 launches through tick 17433,
including 4,352 simultaneous six-bit reads and 640 pairs of physical
writes. Each recorded segment is ordinary forward Rule 30.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityBankMachine
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_bank
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_bank --full
```
