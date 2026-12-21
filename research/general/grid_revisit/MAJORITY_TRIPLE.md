# Arithmetic immediately after the moving break

The [moving oscillator](MAJORITY_SCAN.md) can use the **actual pair produced by
a failed transition** in another operation one tick later. Three neighboring
cells of the memory supply the operands. The distance to the first nonzero
cell selects the operation. There is a precise masking condition for each
intervention, including instances where the next selected output ignores
the pair.

## Rule 30 on an arbitrary row

At some tick choose an integer site `p`. Suppose the following cells appear
in increasing physical order. Either infinite continuation is arbitrary.

```text
e d h   0 repeated j times   1 1   u v
                             p
```

Here `u OR v = 1`. Set `t = floor(j/2)` and `q = p-t`. The moving pair
starts at `p+2,p+3`, then moves one site west per tick. At elapsed ticks
1 through `t+1` it alternates 00, 01, 00, 01. The next tick writes a pair
`L,R` at `q,q+1`. It fails the normal transition precisely when `h=1`
or when `j` is even and `d=1`. In particular `h=1` means this is the first
break. The next ordinary update consumes these newly generated cells.

| j mod 4 | L | R | Site at tick t+3 | Value there |
| ---: | --- | --- | --- | --- |
| 0 | d XOR h | NOT h | q | e XOR (h OR d) |
| 1 | h | 1 | q−1 | e XOR (h AND NOT d) |
| 2 | d | h | q | e XOR NOT d |
| 3 | h | 0 | q−1 | e XOR h XOR d |

In residue 2 the pair contains both original bits in order `d,h`.
The next eastern output is a physical XOR of the next incoming bit with
`d OR h`. The incoming bit already depends on `h`, so `h` cancels in
the formula expressed in terms of the three original cells.

The proof consumes two zeros at a time. One tick replaces the triple
`h,d,e` by `h,d XOR h,e XOR (d OR h)` and complements the pair OR.
After two steps this transformation restores the triple. The two residual
lengths then need only a three-tick local check. This holds for every
natural `j` and does not require a bounded simulation.

## Causal checks at the failed pair

Write `c = t mod 2` and take `h=1`. On a second, diagnostic run, change
the pair at tick `t+2` while leaving all surrounding sites unchanged.
This table gives the exact conditions for the selected output to change.

| Replacement | j even | j odd |
| --- | --- | --- |
| Both cells set to their unbroken values | d OR c | d = c |
| Complement only L | c = 0 | d = c |

The ordinary run contains no such edit. A replacement can cancel in the
selected output even when changing just the western cell has an effect.

## A trigger that always matters

One further tick removes that masking. The only extra guard is at
`j=0`, where the shifted panel supplies zeros at `p+4,p+5`. For every
positive distance both continuations remain arbitrary.

Choose the site `i` that receives the trigger, namely `q` if `j` is odd
and `q+1` otherwise. At tick `t+2` this bit equals `h` for odd `j` and
`NOT h XOR c` for even `j`. In either case changing `h` from zero to one
flips the trigger away from its normal value. Its eastern neighbors at
`i+1,i+2` have high OR. One tick later `i+1` contains the complement of
the trigger. The two-step [fixed-site XOR](../../../Rule30/GridWireHead.lean)
at `i` consumes the trigger and its two western neighbors. At tick `t+4`
the result at `i` equals

| j mod 4 | Value at the trigger site |
| ---: | --- |
| 0 or 1 | NOT e XOR h |
| 2 | e XOR (d AND NOT h) |
| 3 | NOT e XOR (d AND NOT h) |

In the original three memory digits the arithmetic has a mask for some
inputs. In the *generated trigger* the sensitivity is unconditional.
When `h=1`, restoring only that trigger to the value expected on an
unbroken beat reverses both the eastern selector and this arithmetic
result. This holds for all `d,e`, including count 8 below.

## Replays

```sh
python -m research.general.grid_revisit.grid_revisit_majority_triple 3
python -m research.general.grid_revisit.grid_revisit_majority_triple 3 --edit west
python -m research.general.grid_revisit.grid_revisit_majority_triple 8 --edit trigger
python -m research.general.grid_revisit.grid_revisit_majority_triple 1 --weights 1 --alarm
RULE30_SHIFT_DOCK=1 python -m unittest discover -s tests/python/general -p test_grid_revisit_majority_triple.py
```

A shifted weighted source supplies the actual three cells on the later
sweep. For the default weights 1, 2, 4, 8 the AVX-512 results are

| Count | j | h d e | L R | Output | Both repaired | L complemented |
| ---: | ---: | --- | --- | ---: | ---: | ---: |
| 0 | 0 | 000 | 01 | 0 | 0 | 0 |
| 1 | 0 | 110 | 00 | 1 | 0 | 0 |
| 2 | 1 | 100 | 11 | 1 | 0 | 0 |
| 3 | 0 | 100 | 10 | 1 | 1 | 0 |
| 4 | 3 | 111 | 10 | 1 | 0 | 0 |
| 8 | 5 | 111 | 11 | 1 | 1 | 1 |

At count 8 the first output is masked. The following arithmetic result changes from one to zero when the trigger is flipped. The default observation chooses the
first nonzero pin, using pin zero when the count is zero. This positioning
is external. The optional stationary marker is controlled by a separate,
earlier transition on the same orbit. The later arithmetic has no proven
route to that marker.

## Lean

Under `Rule30.Grid.Revisit.Majority.Higher.Triple`, the arbitrary-row theorem
[`Track.compute`](../../../Rule30/GridRevisitMajorityHigherTriple.lean)
proves the entire local transition. [`Track.firstFailure`,
`Track.operation`, `Result.write`, `Result.repair` and `Result.flip`](../../../Rule30/GridRevisitMajorityHigherTripleGate.lean)
give the first failure, physical operation and exact diagnostic criteria.

[`Track.high`, `Track.branch` and `Track.restore`](../../../Rule30/GridRevisitMajorityHigherTripleBranch.lean)
prove the two-step guard on the actual trajectory, identify the arithmetic
value, and give the unconditional one-cell intervention theorem.

## The original 48-tick panel

The [original board](MAJORITY_SCAN.md) presents `1000` at `p` through
`p+3`. A gap of at least two becomes the active-pair geometry after one
tick. The gap drops by two and the transformed memory is
`h,d XOR h,e XOR (d OR h)`. For zero gap a direct check suffices.
The excluded gap one is between the first two pins of this clock.

At tick `t+2` the original pair's trigger is at the same position `i`.
For odd `j` the value there is `h`, for even `j` it is `h XOR c`.
The trigger again controls its eastern neighbor and the arithmetic at
its own site at tick `t+4`. With zero gap the result is `e`. With
positive gap it is `NOT e XOR (d AND NOT h)` if `c=1` and
`e XOR h XOR (j mod 2)` otherwise. Restoring just the failed bit
always reverses both results. Gap zero demonstrates why this is distinct
from dependence on the original memory bit `h`.

[`Original.interrupt`, `Original.branch` and `Original.restore`](../../../Rule30/GridRevisitMajorityHigherTripleOriginal.lean)
prove these facts for every raw row satisfying the original contact.
To choose this board pass `--original`. Its observation still requires
the moving origin and it does not carry the shifted stationary receiver.

```sh
python -m research.general.grid_revisit.grid_revisit_majority_triple 8 --original
python -m research.general.grid_revisit.grid_revisit_majority_triple 8 --original --edit trigger
```

The trigger also [switches a stationary instruction](MAJORITY_STATIONARY.md).
On the [shifted board](MAJORITY_SHIFT.md) this coexists with a
separate early positivity test and its all-time alarm.
