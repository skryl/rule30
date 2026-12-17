# Dispatch from a physical residue controller

[Rule30.DoubleLiveRouteMod](../../../Rule30/DoubleLiveRouteMod.lean) generalizes
the [two growth modes](../live_parity/README.md) to arbitrary finite tables.
Each code fixes a finite set of control states, an initial state, a
positive modulus R, and an odd fast credit F ≥ 3. A state selects a
credit of 1 or F per pair of successful debits. Every credit is an
ordinary INC instruction. The residue starts at zero and advances once
per completed pair, after all its credits.

* At a positive even transfer, a table indexed by the state and residue
  selects the next state. Exchange the active and receiving registers,
  reset the residue and use the new state's rate.
* An unmatched final debit takes a second table's accept or reject
  exit. An initially empty transfer rejects. A rejecting state increments
  forever.

The same 67-site detector works for every code, capacity and operand.
Its literal word appears exactly once on acceptance and never otherwise.
The decoder reads neither a time nor a counter. If the current zero
test is at t, read site 1 at t+58 to get the next credit choice. For
each of the D states i, read the same site at t+58+128(i+1). Exactly
one of these D cells is high, identifying the next state. All taps
precede the next transfer's first instruction, even on the largest
operand. The same first bit on the unmatched final debit chooses the
exit one tick later. A one-site change there reverses that exit's
entire future alarm set.

## What the installation computes

For external capacity m, the working capacity is M = max(m+1,D). Put
S = F^(1+floor(log₂ M)). The C train repeats the same inclusive and
strict unary tests with operand S·n. The B train is independent of n.
Its second bead at address j vetoes a contact unless floor(j/S) has
2-adic valuation k on pass k. At most one pass can ever fire.

The first beads come from a table of only 2R entries per pass. Initially
every entry holds (1, initial state). To build the next table's entry i,
take (w,q) from the old table at 2i mod 2R. Store the following pair.

* The new factor is w times the current credit, reduced modulo 2R.
* The new state is reload(q, w·i mod R).

This update uses only bounded integers and fixed table lookups. At a
grid position j on pass k the entry index is floor(j/(S·2^k)) mod 2R.
For entry (w,q) at i, let r = floor((w·i mod 2R)/2). At offset 0
within the S positions, emit the credit bit of reload(q,r) on even i,
or the accept bit of (q,r) on odd i. At offset 1 plus the state number
of reload(q,r), emit a high lamp. Leave the other lamps low.

At an actual transfer the active amount is F^u·d where n = 2^k·d and
u counts earlier fast passes. The map recovers F^u modulo 2R, the
state and the completed pair count modulo R. The factor of two in the
map width handles even R as well as odd R. No input-dependent loop
trace or register value enters this construction.

## A growing five-transfer cycle

[Seven.physical](../../../Rule30/DoubleLiveRouteModCycle.lean) uses two states,
modulus seven and fast credit three. Start slow. Residue 3 selects the
slow state and all other residues select fast. Residue 0 at the odd
exit accepts. With suitable input one cycle has the following values.

| Active amount | Rate | Pair residue | Next amount |
|---:|---:|---:|---:|
| 32t | 1 | 1 | 16t |
| 16t | 3 | 4 | 24t |
| 24t | 3 | 6 | 36t |
| 36t | 3 | 2 | 54t |
| 54t | 3 | 3 | 81t |

Here 32t is 2 modulo 7. The final amount has the same residue and the
state returns to slow. On n = 2·64^r the ordinary machine and physical
installation reach 81^r·2^(r+1) after 5r transfers. This gives
arbitrarily many genuine changes of rate with net growth.

## Verification and limits

In `Rule30.Two.Scale.Modular`, `Ready.reload` links the live decoder,
next source instruction, exact source count, next physical row and
silence at all earlier ticks. `Ready.terminal`, `Ready.steer`, `valid`,
`simulation` and `classification` cover the exits and input. The
[Python observer](double_live_mod.py) reads the orbit with no reload or
accept table access. One test replaces those tables and all later rate
bits in the observer and gets the same full instruction trace. Other
tests compare physical debit, credit, controller and alarm readings
with a separate ordinary instruction interpreter. The large five-pass
cycles are tested arithmetically and proved in Lean. Raw Python replay
is intended for small capacities because of the stretch.

The observer tracks the pass number and how many earlier rates were
fast to locate debits. The installation reserves space for the bounded
number of passes implied by depletion of the input's factors of two.
The literal detector needs no observer state. The physical control
stripe is preinstalled geometry shared by every operand. A change at
an earlier transfer has no proved effect on later western stripes.
Arbitrary register-machine computation remains open.

```sh
lake build Rule30.DoubleLiveRouteModCycle
python3 -m research double_live_mod 4
python3 -m unittest discover -s tests -p 'test_double_live_mod.py'
```
