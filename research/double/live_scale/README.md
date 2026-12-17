# Growing reloads at a stationary Rule 30 detector

`Rule30.Two.Scale` realizes a family of ordinary two-counter programs.
Each consumes pairs from the active register. A pair pays either one
INC or d consecutive INCs to the other register, where d=2p+1 is any
positive odd integer. Every increment has its own physical time.

The current rate stays fixed for a pass. The finite controller advances
once after each actual pair. At an even, nonempty zero test it chooses
the next rate and reverses the two register roles. An empty first pass
rejects. An unmatched final unit accepts on the X side and rejects on
the Y side. Rejection leads to a perpetual increment loop.

## Strictly growing amplitudes

On input 2^L the fixed fast program reaches register amounts
d^k·2^(L−k) at passes k=0 through L. The previous register is then
empty. Each successful turn multiplies the amount by d/2. For d≥3
these are strictly increasing. `reached` proves the exact source
instruction counts and `growing` relates the corresponding physical
rows on one unedited orbit. `reload` proves a complete pass with its
full count of DEC and INC instructions and no premature alarm.

One example uses p=1 and capacity and input 4. The three controllers
operate on exactly the same physical row.

| Controller | Pass amounts | Final receiving register |
|---|---|---|
| Fast | 4, 6, 9 | 12 |
| Slow | 4, 2, 1 | 0 |
| Three states, switching to slow after two pairs | 4, 6, 3 | 1 |

All three give a single stationary hit at tick 41,787.

## What the input contains

Let m be the capacity, n≤m the number of ones in the input and
S=d^(1+floor(log₂ m)), with floor(log₂ 0) taken as 0. The physical
capacity M=S·m is the same for all n. Each pass repeats the identical
unary operand with endpoint S·n. The other train is a fixed periodic
ruler. Pass k marks odd multiples of 2^k on the original grid when k
is even. The encoder never supplies the sequence of transfers or the
intermediate register values.

The active probe reads the XOR of sites −123 and −57. At pass k let u
count earlier passes at the fast rate. A unit occupies
128·2^k·d^(1+floor(log₂ m)−u) physical ticks. There is room for every
possible number of INCs. `At.next` proves that either completed rate
fits the next pass. The new stride uses the actual choice.

The literal detector of `Double.Live` checks sites −64 through 2 at
every tick. For positive n it fires iff the exponent k of 2 dividing
n is even, at exactly 128((M+1)k+S·n)+59. Zero produces no hit.
`Ready.event` and `classification` prove the entire firing set and
the matching machine halting predicate.

The observer tracks the program, pass number and count of fast passes.
It does not receive n or the two current register values. The different
rates are different interpretations of this common grid. The halt
predicate in this version is independent of the rate. The physical
board is finite for each capacity and this construction does not yield
an unbounded run with ever-growing transfers on a single finite input.

## Verification

```sh
lake build Rule30.DoubleLiveRouteScale
python3 -m unittest discover -s tests -p test_double_live_scale.py
python3 -m research double_live_scale 4
```

`install` constructs the complete finite patch. `replay` generates the
exact portion of that patch inside the requested observation cone. It
compares each physical test against independent register semantics and
checks the halt word on every tick. Tests include a five-credit
transfer, changes of rate, all values at small capacities and a direct
comparison of the finite-cone and complete initializations.
