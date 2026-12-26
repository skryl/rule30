# A live register supplies the chosen operand

A running register bank reads two different addresses, writes its operands
and changes its own stored state. A population test on the same row then
changes the source of a controlled XOR. A further update uses that result.
The time of the test depends only on the length of the initial word.

## What happens before the test

Initialize five independent bits G, Z, U, V, W alongside n input bits.
Let h = floor((n + 1001)/1024). Pad the input on the right with zeros
to length 22 + 1024h. This adds at most 1023 bits. The padding aligns
the earliest possible signal from the counter with the register cycle.
The [initial row](../../../Rule30/SuccinctBalanceCheckOrbit.lean)
has zeros to the west and a fixed period-35 background to the east.

Write m = 266 + 12383h. For every j from 0 through m, the
[visit theorem](../../../Rule30/SuccinctBalanceCheckVisits.lean)
gives the following six observations. Each row of the table uses the
values at the start of visit j. Read a ray i at physical site i + t
at time t = 8192j + offset. Define K = G XOR Z and S = V XOR (G AND U).

| Offset | Ray | Value |
| ---: | ---: | --- |
| 0 | −2054 | K |
| 193 | −2056 | S |
| 277 | −2057 | W XOR (if G AND Z then U else V) |
| 651 | −2055 | U XOR K |
| 651 | −2056 | V XOR NOT K |
| 987 | −2057 | W XOR (if K then U else V) |

Before the final visit, the next state is given by

    G' = NOT G
    Z' = K
    U' = U XOR K
    V' = V XOR NOT (K XOR ((NOT G) AND U))
    W' = W XOR NOT ((NOT Z) AND S).

The state returns after eight visits. In particular, these five bits
alone cannot implement an unbounded memory.

## What the population can change

Take G, Z, U, V, W from visit m. Let A be one if the input is all
zeros, including the empty word. At t = 8192m + 1797, the following
three cells are adjacent.

| Ray | Value |
| ---: | --- |
| −2056 | V XOR (G AND (if A then Z else U)) |
| −2055 | U XOR G XOR ((NOT A) AND (NOT Z)) |
| −2054 | Z XOR (A AND (NOT G)) |

The backing bit on ray −2057 has not yet changed between branches.
One tick later its value differs from the ordinary update exactly
when A is high and both Z and V are low.

For initial state 11110 and h divisible by eight, the final visit
starts at 10100. The [consecutive reads](../../../Rule30/SuccinctBalanceCheckRepeat.lean)
at the same physical position both give NOT A. For n from 0 to 22,
the position is 2,178,813 at ticks 2,180,869 and 2,180,870.
The observation date and position are supplied externally. This
does not establish an intrinsic halt or repeated branching.

## Reproduction

~~~sh
make orbit_fast
lake build Rule30.SuccinctBalanceCheckRepeat
python3 -m unittest tests.python.general.test_complexity_live_select
python3 -m research.general.complexity.live_select --backend avx512
python3 -m research.general.complexity.live_select --backend avx2
~~~

The [replay](live_select.py) samples 1604 windows per launch on
three initial states with both populations. For state 11110 the
four-bit window and following bit are 0000 and 0 on the zero word,
0110 and 1 on the word with a single high. Both native backends give
these results. Set RULE30_LIVE_SELECT_WIDE=1 to include the two long
launches for this state in the unit test.
