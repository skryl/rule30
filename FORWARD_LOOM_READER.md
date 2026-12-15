# A sharp terminal window for Queue histories

Import `Rule30.ForwardLoomHistoryMinimum`. On the same physical rows
as [History](FORWARD_LOOM_HISTORY.md), a passive observer can recover
the input and elapsed time from one moving interval. Its width
depends only on the initial length N. For a fixed N it works forever,
including every ordinary tick after a positive report.

The observer is given the position r of the rightmost one and q cells
read inwards starting there, in decreasing order of site. There is no
supplied input length, elapsed time, clock multiplier or launch number.
Let a = 3(N+3), let K be the tap numbered a+1 on the length-independent
raw Queue seed, and let H be that seed's rightmost one. Write L = H−K.

* With q ≥ L+1, `SparseTag.History.recover` returns exactly the two
  operands m and n, leading bit b and ordinary time t.
* With q ≤ L, it returns no answer. This is sharp. Keeping m, n and
  t fixed and switching b changes none of these q cells. The next
  cell always differs. See `Visit.minimum` and `Visit.branch`.
* At an actual launch the passive function `read` additionally gives
  the command count, program phase and entire source tape. This holds
  on every related row in the simulation and at every launch of the
  perpetual negative ties. See `terminal` and `unending`.

The radius applies to intervals adjoining the rightmost one, with
its position supplied. It does not give a way to certify the last
one from a bounded window or a uniform width over all N. A consumer
can grow the sample until `recover` succeeds. At an arbitrary tick,
including ticks between launches, only the history answer is
guaranteed. The decoder does not recognize launch times.

## The finite test

A candidate with L+1 cells has N ≤ L by strict decrease of the
taps. This bounds both operands by the sample length. For each
candidate input, subtract its known initial right edge from r to
get a candidate time. Check the resulting edge, then compare just
the candidate's L+1 terminal cells against a packed reference.
This reference evolves the upper band of the common Queue seed.
`Clock.reduce` allows reduction of the ordinary phase modulo
P 2^(a+2), with P = 2^28. The test never runs the alarm circuit
or iterates a cyclic tag program.

To prove uniqueness, suppose two terminal words agree only on
their shared part. Both have enough rays to compare phase residues
up to the smaller of their two address precisions. The placement
digits in History determine N and m, hence n. The edge now fixes
time. Changing b shifts the initial Queue reference by exactly
2^(a+1) strobes. That shift first changes ray K, and Rule 30
preserves the rightmost difference in the moving frame at every
tick. This gives both uniqueness and the lower bound.

At a launch, calculate the external strobe period from arithmetic
weights for the recovered input. Add the number of elapsed strobes
to the initial Queue launch rank. Invert the resulting rank by
finding the address and reading the successive three-bit digits.
The procedure is finite but the physical scales make direct
materialization impractical. The passive reader never operates
the stationary four-site alarm. General intrinsic cyclic tag
halting remains open.

## Checks

```sh
python -m unittest discover -s tests -p 'test_forward_loom_reader.py'
```

Python checks rank inversion, source states and the last required
bit on small physical Queue clocks. The all-length and all-time
claims are Lean theorems.
