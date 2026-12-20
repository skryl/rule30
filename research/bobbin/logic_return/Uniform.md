# Online radix-25 input on the five-rule Bobbin source

The input is an integer `a ≥ 0`, given by repeating the same tile `a`
times. The program may emit a new bit for each successive base-25
digit, starting at the low end. Each bit may depend on the entire
input seen so far. All digits and responses occur in the same
autonomous run.

**The number of stages is fixed before compilation.** The source uses
the five original cyclic appendants. The measurements below refer to
source sweep boundaries, whose absolute command times depend on the
changing queue. The construction gives neither a regenerative program
nor a physical halt alarm on Rule 30.

## Exact statement

[Uniform.binary](../../../Rule30/BobbinLogicReturnUniformBit.lean)
proves that for every finite horizon `h` there are two words `m,w`
of high positions modulo five. Choose any starting write phase `p`,
common flanks `L,R` and function `f(j,x)` returning a Boolean. There
is one suffix `v` which works for every count `a`.

    initial queue  = Energy.literal p (m ++ L ++ w^a ++ R ++ v)
    after 3j+5 sweeps, queue[2] = f(j, a mod 25^(j+1))    for 0 ≤ j < h

Here `++` concatenates words and `w^a` repeats one word. Each position
`d` in a word denotes five raw bits with one high at index `d`.
`Energy.literal` also appends `p` lows. The queue index starts at zero.
The theorem ensures that this cell exists. One sweep consumes all the
cells present at its start. No outside updates are performed.

## Why the rate is two digits per three sweeps

The action of a tape on `n` entering write phases is a triangular
permutation. Every tape has order dividing `5^rank(n)` there, where
`rank(n) = n − floor(n/3)`. [Branch.sharp](../../../Rule30/BobbinLogicBranchSharp.lean)
gave a tape attaining this bound on one history for each depth.

[Uniform.uniform](../../../Rule30/BobbinLogicReturnUniform.lean)
provides a simultaneous witness. For any chosen finite horizon one
tile attains the bound at **every** smaller depth and on **every**
entering phase history. Four [short bases](../../../Rule30/BobbinLogicReturnUniformSeed.lean)
cover the possible nonzero root shifts and masses up to powers.
Their first two phase coordinates make a cycle of length 25.
On triples there are five cycles, each passing through one of the
points `[0,0,i]`. The section of the 25th power at each point has
nonzero shift and mass again. Independent corrections localized to
those five points install the next three levels recursively.
The tile can depend on the depth.

For this tile, [Uniform.detect](../../../Rule30/BobbinLogicReturnUniformRun.lean)
shows that the entire sequence of actual write positions through
sweep `n` agrees for two populations exactly when their counts agree
modulo `5^rank(n)`. The starting position and both flanks can be
arbitrary, provided they are shared. At the first sweep that can detect
digit `k`, adding `5^k·b` to the count shifts that position by `d·b`
modulo five for a nonzero `d`. The slope can depend on the preceding
data. [Uniform.first](../../../Rule30/BobbinLogicReturnUniformDigit.lean)
places this sweep at `floor(3k/2)+1`, with digit zero the least significant.

| Sweep | New information in the write trace |
| --- | --- |
| 1 | Count modulo 5 |
| 2 | Count modulo 25 |
| 3 | Free Boolean response to the first 25 cases |
| 4 | Count modulo 125 |
| 5 | Count modulo 625 |
| 6 | Free Boolean response to all 625 cases |

At the end of each pair of new digits the next write position contains
no additional count information. A [correction](../../../Rule30/BobbinLogicReturnUniformSet.lean)
at just this depth can independently change its value subject to one
zero-sum constraint on each family of five siblings. Two adjacent
representatives per Boolean are enough to meet that constraint.
[Uniform.online](../../../Rule30/BobbinLogicReturnUniformOnline.lean)
gives the phase result at each third sweep. Previously installed
outputs persist because each new correction leaves all earlier phases
unchanged.

A [leading word](../../../Rule30/BobbinLogicReturnUniformPilot.lean)
with a surviving descendant for every entering history turns this into
a fresh binary output. The first high of the next queue has position
equal to the current write phase plus a known offset determined by
the past. An [affine change of labels](../../../Rule30/BobbinLogicReturnUniformDriver.lean)
selects birth 1 or 4 for a high, and birth 0 or 2 for a low. The
third cell of the resulting appendant therefore contains the desired
bit two sweeps after the write phase is set.

## Reproduce the two-stage construction

The [Python compiler](bobbin_logic_return_uniform.py) accepts the
25 and 625 output bits in ascending residue order. Its concrete pilot
is `012` repeated four times, the population tile is `0341`, and the
initial phase is zero. The default first bit tests whether the low
radix-25 digit is even. The second tests whether the two digits match.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_uniform 0 1 26 27 625 651
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_logic_return_uniform.py'
```

| Count | Low digit | Next digit | Sweep 5 | Sweep 8 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 1 | 1 |
| 1 | 1 | 0 | 0 | 0 |
| 26 | 1 | 1 | 0 | 1 |
| 27 | 2 | 1 | 1 | 0 |
| 625 | 0 | 0 | 1 | 1 |
| 651 | 1 | 1 | 0 | 1 |

The example uses `1,333,910 + 20a` initial raw bits. The replay uses
a shared concatenation tree to perform all binary source updates.
All 625 distinct low two-digit cases were replayed against the two
example tables, covering 9,567,851,391 source commands across the runs.
The tests also compare with an uncompressed binary replay.

### Finite rank certificate for the compact compiler

The concrete compiler has a separate finite verification. It inserts
powers of a correction along closed walks through the finite phase
permutations. The first correction is `0200002222`. The second is
`A 3 A 3333 A^4 3 A^4 3333`, with `A` equal to 25 copies of digit 4.
The first five phase coordinates are fixed by the latter correction.
Every application adds a vector of sixth-phase increments.
There are 3,125 coordinates in that vector, with 625 sibling sums
forced to vanish. The matrix of six cyclic walks has rank 2,500 on
the free coordinates. The first 2,536 columns already suffice.
This calculation is reproducible using [uniform_rank.cpp](uniform_rank.cpp),
with AVX2 selected at compile time when available.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/uniform_rank.cpp -o /tmp/uniform-rank
python -m research.bobbin.logic_return.bobbin_logic_return_uniform --columns | /tmp/uniform-rank
```

The compiler solves only for the reachable addresses of its chosen
first stage. It checks every required increment, including the dependent
ones. The Lean theorem establishes existence for arbitrary finite depth.
The compact implementation and its rank measurement are independent
finite checks of a particular two-stage construction.

## Using one fixed input high at every precision

The optimal construction can change its tile with the requested
depth. A second result keeps **one high at residue four** as the
entire tile, at the cost of a variable warmup. For any precision
`k`, starting write cursor `p` and leading word `L`,
[Reach.fours](../../../Rule30/BobbinLogicReturnUniformReachResult.lean)
supplies one controller and one number of sweeps `n`. Put any count
`a` between `L` and that controller as `[4]^a`. Equal write traces
through sweep `n` imply equal counts modulo `5^k`, on **all**
natural counts. The reverse implication has not been shown. Higher
digits may also affect this trace.

The reason this can work at every precision is that a word with
nonzero phase shift separates the first digit automatically. Five
successive copies have zero total phase shift. Their descendants
include all five translations of the same nonempty word, which keeps
them productive through the next sweep at every phase. Each of the
five possible low digits now has an independently steered route
toward another productive word with nonzero phase shift. The
[controller construction](../../../Rule30/BobbinLogicReturnUniformReachJoin.lean)
meets the common sum and sibling restrictions on the five routes.
Thus one finite controller distinguishes as many digits as requested.
[Reach.strong](../../../Rule30/BobbinLogicReturnUniformReachResult.lean)
also works for any productive tile with nonzero phase shift.

[Reach.constant](../../../Rule30/BobbinLogicReturnUniformReachDense.lean)
uses this separation for **one binary output every sweep** after
warmup. Fix `k,p,L`. There is a single `n` independent of the
requested output length `h` or its table. For each finite `h`
choose a pilot `m` and for each Boolean table `f` choose a suffix
`v`. The following holds for all `0 ≤ a < 5^k`, `b ≥ 0` and `0 ≤ j < h`.

    count          = a + 5^rank(n+h+2) · b
    initial queue  = Energy.literal p (m ++ L ++ [4]^count ++ v)
    after n+j+5 sweeps, queue[2] = f(j, a)

Taking `b=0` permits all inputs below the precision bound. An
arbitrarily large higher part is also allowed above the indicated
band of zero digits. That band ensures that the higher part is
invisible throughout the prescribed response interval. This is a
bounded program with an explicit input promise for the output
theorem. The implication about equal traces has no such promise.
