# A ten-state scan with unevenly spaced counts

The [ten-state theorem](../../../Rule30/ComplexityTen.lean) allows any
number of layers. At each layer each of the ten states has two
destinations and an input bit that chooses between them. Distinct paths
can merge. The starting state is zero. For d layers, one ordinary
Rule 30 cell at site −922,380d − 13 and tick 2,005,560d + 13 is high
exactly when the final state is zero.

The observer needs one bit at a predetermined time. The input encoder
still uses inverse evolution to combine fields. This can make several
input variables contribute to the same initial cell. The result does
not establish L-hardness of ordinary prediction. A [clock spacer](SHIELD.md) achieves
independent input wiring for this same schedule with exponential cost.

## How the scan works

Visit all vertices of a layer in order from 0 through 9. A logical
countdown says how many visits remain before the next active vertex.
The [simple scan](SWEEP.md) uses the physical pulse count directly.
Here a logical value i is stored as a physical count p(i).

| Logical i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Physical p(i) | 0 | 1 | 3 | 4 | 6 | 7 | 9 | 11 | 12 | 13 |

| Logical i | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Physical p(i) | 14 | 15 | 16 | 17 | 18 | 19 | 21 | 23 | 25 |

At most nine vertices remain in this layer and at most nine precede
the chosen destination in the next layer. Their sum never exceeds 18.
The [sensor](../../../Rule30/BobbinLogicTailPrimeWeightSparse.lean)
takes 576 ticks and 854 rays. Its output includes two extra pulses.

* On a positive i it returns p(i−1)+2 and a clear control bit. Subtract
  two to get exactly the code for the preceding position. For example,
  a count of 21 gives 21, then 19. The next step takes 19 to 20, then 18.
* On zero it returns two and sets the control bit. Let k be the remaining
  vertices plus the chosen destination. Add p(k), then subtract two.
  When vertex zero chooses state nine, k is 18. The counter now holds 25.

In the second case the machine adds the smaller possible charge, reads
the input, then adds the difference only for the larger choice. The
same [55 signed operations](../../../Rule30/ComplexityBoost.lean) fit
any vertex, including the two debits and padding. Only one operand in
that block uses the chosen input. Earlier active sensors may still
couple bits during installation. Every intermediate count and flag is
produced on the original orbit.

## A sufficient condition at any width

An [ordered list of counts](../../../Rule30/ComplexityDriftProgram.lean)
of length 2n−1 suffices for n states. Zero must be the only count
represented by zero. Suppose the sensor supplies a true flag there
and a false one at the remaining positions. At position zero let its
output count be C. At every other position i let the output count be
p(i−1)+D, for a common positive D at least C. Add p(k)+D−C on a hit
and always subtract D. This argument only uses the specified positions.
Other pulse counts can have any behavior.

The [physical compiler](../../../Rule30/ComplexityDriftMachine.lean)
also permits time-dependent codes. One sufficient criterion works
with a deterministic count function f. Suppose the range of f(x)−x
has diameter at most δ over counts from 0 through 2n(1+4nδ).
The sensor must still produce the correct zero flag at these counts.
At every step use a code with p(0)=0 and gaps satisfying

    1 + δ(i+1) ≤ p(i+1) − p(i) ≤ 1 + δ(4n−i)     for 0 ≤ i < 2n.

Start with all gaps equal to 1+2nδ. Set the next code to

    q(i) = f(p(i+1)) − f(p(1))     for 0 ≤ i < 2n.

Restore a final gap of 1+2nδ at the far end. Each inherited gap
moves down one index. Its length changes by at most δ, so both
inequalities persist. This is independent of program depth. The next
debit is f(p(1)). On a hit, add f(p(k+1))−f(0) first. The new count
is q(k) at a hit and q(i−1) otherwise. The guaranteed separation keeps
the debit positive, prevents underflow and makes zero unambiguous.

[Gap bounds](../../../Rule30/ComplexityDrift.lean) and
[signed controller instructions](../../../Rule30/ComplexityDriftShift.lean)
are proved in Lean. All counts and commands can be planned from the
program structure and f before the data are known. To use this criterion
for L, the sensor cost, δ and f(0) would need polynomial bounds, with
an efficient initial input map. Constructing such a family is open.

## Reproduce

```sh
make preload_fast orbit_fast
python3 -m unittest tests.python.general.test_complexity_sparse
python3 -m research.general.complexity.sparse 101
python3 -m research.general.complexity.sparse --audit
lake build Rule30.ComplexityTen
```

The [short tests](../../../tests/python/general/test_complexity_sparse.py)
check every required physical count with an independent suffix, then
check the signed program for every vertex, both destinations and both
input values. The [full replay](sparse.py) implements a two-layer
multiplexer. Bit 0 selects state 8 or 9, which tests bit 1 or bit 2.
On 101 the logical countdown visits all 19 positions. The forward
runner checks every intermediate sensor response and the final cell.

The AVX-512 audit checked all 20 intermediate flags and counts on
each of eight orbits. In binary input order 000 through 111, the
5,855,907-cell patches returned `00110101` at site −1,844,773
after 4,011,133 ticks. This is the expected multiplexer truth table.

The audit also compares the **initial** patches. In total 4,096,499
sites vary. Of these, 2,669,500 depend on at least two input bits and
2,187,808 depend on all three. At site −2,998,799, for instance,
the initial bits are `00111100` in the same assignment order. This
is XOR of the first two bits. The present encoder fails the positive
projection test even on this example. Another preparation might pass.

## Testing the initial encoding

[The input-separation theorem](../../../Rule30/ComplexityDriftLayout.lean)
allows the preparation of a plate to depend on its age. After undoing
the earlier slots, each plate must factor into its own fixed-width
region and a common preparation of the untouched suffix. At the raw
start, two ticks into the moving frame, any variable site of that
region must be a copy of its designated input. A fixed prefix can
precede the plate. There is no requirement that a particular number of
clock pulses be used for the preparation.

If these conditions hold, the theorem gives a positive projection for
the whole program, including clipping to the dependency cone. Neither
the physical ten-state execution nor the gap argument assumes this
layout. Establishing such a layout, or another efficient way to place
the inputs, is a separate step.
