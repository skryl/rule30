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

## Replays

```sh
python -m research.general.grid_revisit.grid_revisit_majority_triple 3
python -m research.general.grid_revisit.grid_revisit_majority_triple 3 --edit west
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

The example at count 8 is masked. The default observation chooses the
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
