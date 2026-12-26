# Two successive addresses on one Rule 30 orbit

The [return construction](BANK_VOTE_EAST_RULER_PROGRAM_DRIVE_RETURN.md)
now has a separate 34-ray selector. Its measured output programs a
second, changing choice between two downstream registers. Both stages
recur on a single homogeneous Rule 30 orbit with blank exteriors. No
rule or cell is edited during execution.

All signed indices in this note are **moving rays**. At time `t`, ray
`i` means the ordinary physical cell at `i+t`. The fixed receivers
below are fixed in that frame only. For example the first launch
reads ray −33 at tick 2240, physical site 2207. These are external
observations of real bits and local transfers. There is no intrinsic
halt event.

## First selector

The initial high rays are 0, −17, −18, −19, −21, −22, −23, −24,
and −26. Seven independent inputs `p,q,A,B,E,g,z` occupy −15, −16,
−29, −32, −33, −34, −35 respectively. All other rays start low in
the basic panel. An arbitrary western extension is permitted.

For each `L=8192m`, use the following offsets from L.

| Offset | Raw values or event |
|---|---|
| 128 | Rank 0 at −15 carries p, rank 1 at −16 carries ¬q and the guard at −14 is low. |
| 129 | The CNOT produces `c = p XOR ¬q` at −16. |
| 2048 | Rank 5 is at −29 when c is high and −32 otherwise. The two stored values are `A XOR c` and `B XOR ¬c`. |
| 2049 | The selected register makes an actual CNOT into its western neighbor. |
| 2240 | Ray −33 carries `O = E XOR (c ? A : B)`, equivalently E XOR the complement of the updated selected value. |
| 2241 | Ray −35 updates by XOR with the OR of rays −34 and −33. |
| 8192 | The 34 eastern rays have reset. The pair g,z on −34,−35 may have changed. |

The selected register complements after every additional 2048 ticks
from **any** phase, so the write recurs and is restored. Its input is
not permanently destroyed. The 8192-tick two-bit update has seven
distinct maps across the boards. A low c holds both bits. For
`p=0,B=1`, the exact update is
`g' = g XOR (c AND ¬O)`, `z' = z XOR (c AND g)`.
After two cycles g is restored and z has changed by `c AND ¬O`.
For `p=q=0,B=1,E=0` the new g enters a literal CNOT into z one
tick into the following block.

See [periodic, rank, held, selected](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRun.lean),
[block, reuse, writeAgain](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchExecute.lean)
and [literalSite, fixed, levels](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchPanel.lean).

## The result controls the next address

Fix `p=q=0,B=1,E=0`. Supply three more independent bits U,V,W on
−36,−37,−38. The 40-site version also starts with a high at −39
to anchor the address scan. For every cycle including the first,
use the **current** U,V,W,g,z at its start. At the write offset
the actual rays −36 and −37 become `U XOR g` and `V XOR ¬g`.
Only the selected operand toggles at that observation. The read
offset places a function of that operand at −38.

| A | Write offset | Read offset | New observation at −38 |
|---|---:|---:|---|
| 0 | 788 | 1352 | `W XOR ¬(g ? U : V)` |
| 1 | 348 | 1068 | `W XOR g XOR z XOR (g ? U : V)` |

The first selector's raw O at +2240 is A here. The next cycle uses
`r = g XOR ¬O` as the actual address and `z XOR g` as the second
stored bit. Thus the selected destination alternates for A=0 and
holds for A=1. This second selection uses the state produced on the
orbit. Each row has a fixed A and the offsets differ between modes.
The theorem does not give an arbitrary instruction stream. The formulas
concern the specified snapshot in each block and use whatever U,V,W
the physical evolution has produced at the next boundary.

See [dynamic and nextAddress](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchNext.lean)
and [pinsDown, installAll and repeating](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchLong.lean).

## Higher ranks and compact inputs

For a finite row with right edge zero and a high beacon at zero,
take the rightmost disagreement of the moving row at `64 × 2^k`
with its initial value. A sufficient finite suffix starts at the
leftmost high minus twice this time. Its packed XOR difference yields
the exact address by the most significant set bit. Any shorter suffix
with a nonzero difference suffices. The rank locations strictly move
west.

Changing a literal at a rank keeps its own address and all earlier
ones. The entire hierarchy still exists farther west, but addresses
can move. In the single-high seed, changing −15 preserves −15,−16 and
moves the rank-2 marker from −24 to −22. An adjacent next marker at
distance one or two is protected by the stronger stability lemma.
The loader therefore recomputes each next position from the prefix
before inspecting the next input bit. The rank statements hold on
the **final** loaded row.

* [Locate](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnLocate.lean),
  [Field.continue](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpine.lean),
  [Field.stable](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineStable.lean)
  and [compile, independent, markerPin](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineLoad.lean)
  establish location, stability and the literal installer.
* [instruction and ordered](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineProgram.lean)
  use triples `[0,b,d]` on consecutive ranks. At every odd multiple
  of the target rank's time, the previous ranks have reset and the
  target equals ¬d. After the ceiling of half the ray distance it
  carries `¬d XOR b`. That bit controls a further physical transfer.
  The whole ordered family recurs.
* [expanded](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchExtend.lean)
  and [controls](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchChoice.lean)
  add arbitrary operands starting at rank 21 on the seven-input board.
  Reversing a literal reverses both a raw data bit and the next immediate
  versus delayed choice, preserving all earlier data and dates through
  its handoff, even if the later inputs differ.
* The sharper cycle bound puts rank `7+k` strictly west of `−33−k`.
  Consequently the 40-site two-stage selector supports arbitrary
  additional literals starting at rank 13. At **every** read offset
  the bit on −38 starts a chain. For any starting phase, sampling every
  64th block gives the counter law on both the data and subsequent
  branch at every higher rank, by
  [ray and stream](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchPath.lean).
  This is a chain of local CNOTs with intervening operands and waits.
  It does not transport an unchanged output bit through an arbitrary row.
* [compact, reconstruct and wireCost](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCompact.lean)
  bound the full binary word including the negative start coordinate
  and zero-run headers by `100+2n+n(61+2n)` bits for n added literals.
  For the separate single-high seed starting at rank k the bound is
  [25+2(k+n)+n(35+2(k+n))](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSize.lean).

The address scanner can take exponential time. Expanded initial width
and elapsed time can also be exponential. These bounds concern succinct
inputs. They give neither an efficient explicit initialization reduction
nor universality.

## Native checks

Build the usual `orbit_fast` runner. From the repository root run

```sh
g++ -O3 -std=c++17 native/ruler_selector.cpp -o /tmp/ruler-selector
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector --backend avx512 --search /tmp/ruler-selector
```

The AVX2 and AVX-512 searches agree on two candidate pairs in the
specified 18-bit mask family at times 256, 512, 1024, 2048. Searching
the next 256 offsets for the fixed −33 readout retains only
`(2048,3036,29,32,2240)`. Physical suffix replay checks 128 boards
through three returns, all 64 downstream inputs through five returns,
and four ordered pairs using twelve adaptive ranks. The Lean proofs
establish the unbounded recurrence. The experiments only check finite
examples. See [search](../../../native/ruler_selector.cpp) and
[replay](coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector.py).

[steer](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchSteer.lean)
also proves independent control on the **second** selector's chain
starting at rank 13, with arbitrary earlier inputs and arbitrary
changes to later inputs. In the anchored example
`A,g,z,U,V,W=0,1,0,1,0,1`, the first new rank is ray −45. For launch
times 1352 and 9544 the handoffs from −45 to −46 finish 13 and 12
ticks after launch, respectively. The rank-13 literal alone reverses
both the sampled output and the following immediate versus delayed
decision. At the launch 524288 ticks after the first, both quantities
have reversed on each row. The check follows every intermediate
handoff with the unmodified native runner.
