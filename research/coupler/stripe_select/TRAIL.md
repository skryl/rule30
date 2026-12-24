# A second bit survives a constant address

The [addressed write](README.md) passes the selected value to
the next block. A second signal also reaches that block. It carries
the first record after the preceding write, even if the address no
longer distinguishes the two histories.

Here are two forward replays with the same tape. Only the initial
address changes. After three pass-throughs, write to a pair of zeros
and send the freshly written one. The next block contains 0, 1 and
forwards the changed bit. Write R(t,j) for physical cell j+t.

| Input | Address at 256 | R(320,0…6) | R(320,7…9) | R(321,6) |
| ---: | ---: | --- | --- | ---: |
| 0 | 1 | `1111011` | `111` | 0 |
| 1 | 1 | `1111011` | `001` | 1 |

At tick 321 the last column is **physical site 327**. The
previously written data change a cell of the new record, with no
simulator intervention. Both copies of the new Q agree at tick
320. At the next tick one copy takes part in the operation.

## The second operation

At the start of a transfer let b be the incoming address and P
the post-write first bit at the sending end. The first five sender
cells read b, 1, P, P, 0. Anything may follow. Let Q′ denote the
new second bit at the receiving end, and D any positive multiple
of 64. Offsets below refer to the receiving block in the moving
frame.

| Tick | Offsets | Values |
| --- | --- | --- |
| D | 0…6 | Usual seven-cell result |
| D | 7…9 | b AND NOT P, NOT P, b |
| D + 1 | 4 | Q′ |
| D + 1 | 5 | NOT Q′ AND b AND NOT P |
| D + 1 | 6 | Q′ XOR NOT P |
| D + 1 | 7 | b XOR NOT P |

Thus the sender's first data bit and the incoming address
both affect the receiver after it has already sent its own
command. The [ten-cell front](../../../Rule30/CouplerStripeSelectTrailFront.lean)
needs no data from farther east. After ten blank steps the possible
patterns lie in six [phases](../../../Rule30/CouplerStripeSelectTrailPhase.lean)
at the relevant residue modulo four. The proof propagates those
phases to six ticks before output, then checks the final
[collision](../../../Rule30/CouplerStripeSelectTrailMeet.lean).

## Hiding and recovering a decision

Start with input a and a pair p, p in mode f. Its outgoing address
is p XOR f regardless of a, and its first stored bit becomes
p XOR a. Now let the next pair have second operand q. At D + 1
in this second block, site 6 holds q XOR f XOR a. Choosing q = f
gives the original address exactly.

The [literal chain](../../../Rule30/CouplerStripeSelectTrailChain.lean)
and [variable schedule](../../../Rule30/CouplerStripeSelectTrailCode.lean)
have the same property. The [reset theorem](../../../Rule30/CouplerStripeSelectTrailReset.lean)
covers two rows differing in just one cell after an arbitrary
number of earlier pass-throughs in the 64-tick layout.

This is a fixed one-block delay. It gives no selector for an
arbitrary older record and no source of fresh blocks during a run.

## Replay and proof

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_trail --prefix 3
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_trail
lake build Rule30.CouplerStripeSelectTrailReset
```

The native two-write test covers all 128 settings of the six
record and mode bits and the initial address. Separate scalar tests
vary the initial eastern cells and the lengths of the gaps.
