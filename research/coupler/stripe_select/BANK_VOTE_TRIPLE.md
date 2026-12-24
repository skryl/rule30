# A recurring Toffoli with two restored physical controls

The [chain of transfers](BANK_VOTE_FLOW.md) does more than
successive CNOTs. **Every two consecutive handoffs write a
Toffoli target.** The result becomes the next source and
affects a later timing choice. On a particular recurring
short scan both original controls also return to their own
moving addresses at completion. The next depth scan receives
all three cells.

## Why an AND appears

At one open tick read four adjacent cells in increasing
physical order.

```text
cell           X     A     B     0
role         spare target source guard
```

The first handoff shifts the source one place west in the
east-moving frame. It computes A XOR B. Simultaneously the
cell to its west changes to X XOR (A OR B). These two cells
are the next source and target. During any wait they
complement together. So the next handoff writes

```text
[X XOR (A OR B)] XOR [A XOR B] = X XOR (A AND B).
```

The [target theorem](../../../Rule30/CouplerStripeSelectBankVoteTriplePair.lean)
holds for every adjacent pair in the infinite chain. A later
source uses the result directly. The following guard decision
compares this result to a bit of phase information from the
east. At any chosen handoff of any selected recurring depth, all
eight input triples are realizable on finite initial rows with
the same open tick and strict eastern continuation.

## A full three-cell gate

A short physical pattern also restores both controls. Take the
three bits X,A,B followed immediately to the east by 000001.
The two remaining cells of the maximum light cone may take
either value independently. Follow the original handoff rule.

| B | First transfer | Second transfer | Three cells at completion |
|---|---|---|---|
| 0 | After one tick | After two ticks total | X, A, 0 |
| 1 | After one tick | After four ticks total | X XOR A, A, 1 |

These are the same three right-moving addresses throughout.
The guard supplies the completion time. In particular, the
full gate needs no common externally selected duration.

## Where it recurs

Use the [depth row](BANK_VOTE_DEPTH.md) with the original high
input. The following three physical cells are the only variable
initial sites. The formulas specify them for a desired **first
open-tick triple** X,A,B.

| Initial site | Loaded value |
|---|---|
| −7 | X XOR (A OR NOT B) |
| −6 | A XOR NOT B |
| −5 | NOT B |

All eight literal patterns occur. The all-zero patch gives
the original high row and first triple 0,0,1.

Check the 29-cell launch word on sites t + 3 through t + 31
and require a high cell at t − 3. These matches are precisely
S = 4096 + 8192n. At each match the short scan completes at
S + 6. The cursor waits one tick. At S + 7 the moving slots
−7, −6, −5 hold the open-tick triple, followed by 000001.
On successive matches X stays fixed and both controls
complement. The two transfers finish at S + 9 or S + 11.

Write Z for the actual target at completion. At the next
depth launch, S + 4096, the same slots contain

```text
Z XOR NOT A       A XOR NOT B       B
```

Changing Z while preserving its strict east side changes
the next input at that slot. For A = B = 1 the payload is
transmitted **without inversion**. The next scan reads the
changed bit and flips it back. These active visits recur
indefinitely for either X on the corresponding seeds.

## What this establishes

The nonlinear law concerns the actual three cells at the open
tick. Their encoding from the initial cells involves a nonlinear
change of coordinates. For instance, if the three literal initial
bits are U,V,W, the first target at completion simplifies to
U XOR W. It would be inaccurate to call that end-to-end function
a Toffoli of U,V,W. The control restoration applies to the
six-bit suffix above. Other positions in the infinite chain
have the target law alone. The recurring gate by itself gives
no general program simulator.

## Verification

- [Nine-cell pattern](../../../Rule30/CouplerStripeSelectBankVoteTriplePort.lean)
  and [variable completion](../../../Rule30/CouplerStripeSelectBankVoteTripleRestore.lean)
- [Actual handoffs](../../../Rule30/CouplerStripeSelectBankVoteTripleLiteral.lean)
  and [path to the next depth scan](../../../Rule30/CouplerStripeSelectBankVoteTripleReturnPath.lean)
- [Infinite and all-input statements](../../../Rule30/CouplerStripeSelectBankVoteTripleResult.lean)

The [replay](coupler_stripe_select_bank_vote_triple.py) uses ordinary
light cones. It checks all eight inputs, the variable stopping
times, all consecutive handoff pairs in the requested sample
and the three cells at the next scan.

```sh
lake build Rule30.CouplerStripeSelectBankVoteTripleResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_triple --visits 4 --gates 256
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_triple
```
