# A changed zero selects programmable physical writes

Prepare two finite menus independently of the arithmetic inputs.
Each slot contains two literal operands and an OR or NOR instruction,
or an explicit end symbol. Let `p = [j ≠ 0]` and assume `i ≥ p`.

* If the debit leaves zero, a local path visits the slots of menu p.
  It sees their actual operands, an intermediate OR and the requested
  replies at a rate of one slot per two ticks.
* On any positive result the **same cells relative to the selected
  path** are independent of both menus. This includes the old inputs,
  intermediates and final replies. They can still contain arbitrary
  bits, including coincidental matches.

For fixed counts and a fixed guard, changing a menu changes a selected
response cell **if and only if** the result is zero and the two
requested replies there differ. The site and date being compared are
identical across these launches.

[Sensitivity and end symbol](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepGateRoute.lean) ·
[Complete construction](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepGateMachine.lean) ·
[Local arithmetic](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepGateCircuit.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_sweep_gate.py)

## Which rays enter the program

Use the [independent paths](TWIN_GATED_PARITY_SWEEP_JOIN.md) with
n-bit inputs, k slots and extra capacity. The marker is at
`F = J_(n+10k+1)`. The first detector reports p and the guard
bit. The primary walks west until it finds a mismatch with its
fixed reference. Call that ray q. On the next tick the primary
is at q. This is the activation point.

The first differing ray is F when `i−p=0`, and satisfies
`q+10k < F` otherwise. Install both menus exclusively in the
10k rays immediately above F in ray order. Changing those inputs
cannot alter any lower ray at **any** later tick. In particular,
the search path itself is common to all choices of menus.

A second cursor can test exact co-location at activation to report
whether the programmable field was selected. Its position is
derived independently from the same initial mark. The path to the
gates, their values and the response sensitivity theorem require
no such test.

## What an active slot does

At activation begin walking four sites west per tick. Every second
tick the cursor is at ray `q+10s`, for slot s starting from zero.
From there read five cells one through five sites west for p=0,
or six through ten sites west for p=1. At the following slot the
prior output is either five sites east or at the cursor.

| Stage | Actual local values in increasing ray order |
|---|---|
| Slot begins | a, b, 0, 0, z |
| One tick later, last three rays | a OR b, b, z |
| Two ticks later, last ray | z XOR (a OR b) |

The instruction bit z selects OR at zero and NOR at one. An end
symbol sets the third cell of the first row high. The
[admission proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepGateAdmit.lean)
and the first such symbol distinguish a genuine finite end from
stray bits on a miss. The earlier slot's output is not a later
slot's operand.

## Why the loader does not need the counts

For a zero result there are just two possible pulse counts, one
for each p. Both are determined by capacity alone. The
[loader](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepGatePin.lean)
fills the initial program rays from low to high. It computes each
cell's action under its prescribed trace and flips that initial
bit if necessary. The local rule preserves a first difference,
so this forces that exact value without spoiling earlier placements.
Only input words are supplied this way. Rule 30 forms the intermediate
and final results. The ordinary launch keeps a western checkerboard
and an eastern blank.

The uniform construction uses bank capacity n+10k+2. Its physical
size and delay can be exponential in k, and k is fixed before launch.

## Finite forward checks

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_sweep_gate --full
```

The compact replay uses the actual tap spacings at small widths,
with marks 135 and 145. Its respective zero alignments are 3,584
and 8,192 pulses before the extra payment bit. These are smaller
examples of the spacing conditions. The full replay compares two
menus on 32 ordinary orbits, testing both guards, both payment
values and both outcomes. For two slots and guard zero the observed
responses are

| Paid | Changed front | Chosen ray | First menu | Second menu |
|---:|---:|---:|---|---|
| 0 | 0 | 145 | 00 | 11 |
| 1 | 0 | 145 | 10 | 01 |
| 0 | 2 | 124 | 10 | 10 |
| 1 | 1 | 123 | 01 | 01 |

This is conditional access at a computed location. The proof says
nothing about suppression of unrelated updates elsewhere, including
the marked region on a miss. The passive observers do not drive the
automaton. Recycling a response as a fresh instruction over
unbounded memory remains open.
