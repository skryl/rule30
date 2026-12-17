# What a width-based external reader can do with an XOR rule

How much of a halting reduction can come from the observer? To isolate
its role, give the observer a very simple physical system. In **Rule 60**
each new cell is the XOR of its left neighbor and itself. Two initial 1s
suffice for the experiment below. The cells only compare an input index
to a proposed one. The observer verifies the computation.

This is a control for the [Rule 30 reader](../../../guide/universality.md#what-the-external-reader-verifies).
The two constructions have different encoders and schedules. They share
the same observation restrictions. A stateless observer calculates a
test length from the current trimmed width $W$, skips a constant number
of cells and checks at most $\lfloor\log_2\log_2 W\rfloor$ adjacent
cells for zeros. This bound excludes locating the ends and processing
the width.

## A row that recognizes its own index

Encode a natural number $i$ with two 1s separated by a distance
$L_i=3\cdot2^i$. All other sites start at zero. The leftmost 1 stays
in place and the rightmost one moves east by one cell per tick.
Hence $W=1+L_i+t$.

For $W>1$, let $m$ be the number of trailing zeros in the binary
representation of $W-1$. Put $n=2^m$. **Skip the rightmost 1. The
next $n$ bits are zero exactly when $m=i$.** This fact holds before
applying any reading budget.

Represent a row by a polynomial over the two-element field. The
coefficient of $z^j$ is the bit $j$ cells west of the rightmost 1.
Each tick multiplies the polynomial by $1+z$. At tick $t$ it is

$$
(1+z^{L_i})(1+z)^t.
$$

For $t>0$ write $t=2^k u$ with $u$ odd. Repeated squaring gives
$(1+z)^t=(1+z^{2^k})^u$. Its first nonconstant term is $z^{2^k}$.

* If $m=i$, then $W-1$ and $L_i$ are both odd multiples of $n$. Their
  difference $t$ is divisible by $2n$. Both factors have zero coefficients
  in degrees 1 through $n$, including at $t=0$.
* If $m\ne i$, then $t>0$ has exactly $\min(m,i)$ trailing zeros.
  The first nonconstant term has degree $2^{\min(m,i)}\le n$.
  The second initial 1 cannot cancel it because $L_i$ is larger.

## Where the computational work goes

Take any recursively enumerable set $A$. Fix a total computable
predicate $V(m,h)$ such that $m\in A$ exactly when some $h$ passes it.
For machine halting, $h$ can encode a finite record ending in a halt.
Checking one such record always terminates.

The reader factors $W-1=2^m(2q+1)$, and takes $h$ to be the number of
trailing zeros of $q+1$. Reject for $W<2$, if $2^m$ exceeds the reading
budget, or if $V(m,h)$ fails. Otherwise perform the zero test above.

Every accepted row has $m=i$ and $V(i,h)$. Conversely, fix a witness
$h$ for input $i$. All choices $q+1=2^h(2r+1)$ with $m=i$ give the
right proposal. Their widths grow without bound, so eventually the
budget suffices and the orbit reaches all those widths. Thus the
external test succeeds arbitrarily late precisely on inputs in $A$.

Even when $A$ is the halting set, the evolution is the same XOR
operation. The verifier determines which set the observer recognizes.
This is why a reduction with this interface alone cannot establish
universal computation by the cells. The example makes no classification
of Rule 60 or Rule 30 under other definitions of simulation.

## Reproduce the calculation

Run from the repository root.

```sh
python3 -m research rule60_control
python3 -m unittest tests.python.general.test_rule60_control
```

At $W=65{,}541$ the proposed input is 2 and the test length is 4.
With the external predicate set to true, the following rows isolate
the input check.

| Encoded input | Tick | Skipped cell | Four cells toward the left | Match |
| --- | ---: | --- | --- | --- |
| 1 | 65,534 | 1 | 0101 | No |
| 2 | 65,528 | 1 | 0000 | Yes |
| 3 | 65,516 | 1 | 0001 | No |

The [script](rule60_control.py) evolves the rows directly and checks
the identity on 150,000 samples. The [tests](../../../tests/python/general/test_rule60_control.py)
also compare the packed update with the sitewise rule and exercise
the budget and independent verifier. The argument for all inputs
above is a mathematical proof. The finite replays are regression checks.
