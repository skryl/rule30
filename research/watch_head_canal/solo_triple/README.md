# Which changes on a moving tap can break the 137-tick clock?

A rising pair `01` and a falling pair `10` can each be sent to site zero.
A bare pair cannot authenticate a visit. **Every one of the four pairs
occurs arbitrarily late on every Track singleton tap**, including on
nonhalting inputs. Opening the receiver at every tick would eventually
accept any nonempty pair condition.

Import `Rule30.WatchHeadCanalSoloTripleResult`. The results are in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple`.

## The interface

At time zero, choose one fixed preparation for all sites strictly west
of site `j`. The three bits `x,y,z` at sites `j,j+1,j+2` vary freely.
So does **every** cell farther east, independently of the three bits.
A truth mask `m` returns bit `x + 2*y + 4*z` of `m`.

[TwoFive](../../two/five_receiver/README.md) already establishes the 24 possible
masks for a detector with the full second row and realizes the catalogue
with its own stationary alarm. Here the upper bound allows the *entire
strictly western history from tick zero* (`West`, `universalBound`).
The lower bound uses only a break of period 137 at site zero (`localClock`).
The preparation can depend on the mask, and the input site can be the
same for the whole library. Every `j ≥ 205` works.

For either fixed predecessor `p` at `j-1`, exactly 16 masks are possible
(`fixed`). The two lists overlap on eight masks (`counts`).

| p | Allowed masks, hexadecimal |
|---|---|
| 0 | 00 01 10 11 44 45 54 55 aa ab ba bb ee ef fe ff |
| 1 | 00 01 10 11 46 47 56 57 a8 a9 b8 b9 ee ef fe ff |

The equalities are `m[2]=m[6]`, `m[3]=m[5]=m[7]`, and
`m[1]=m[2]` for high `p` or `m[1]=m[3]` for low `p`. With high `p`,
the tails `(100)∞` and `(010)∞` give the same whole next row. With low
`p`, the tails `1000…` and `1(100)∞` give the same second row and
identical first rows strictly to the west. Applying the high-predecessor
argument farther east supplies the other collisions. The proof uses
unrestricted continuations. Encoded inputs or a required blank tail
can change the obstruction.

Each preparation consists of the period-137 plate followed by 33–68
literal cells immediately west of the input. The certificates in
`TripleData` and `TriplePath` check the uncertain eastern edge after
each 11-tick step. Every case forces either [a B001 launch](../solo_retry/README.md)
or the [permanent lock](../solo_lock/README.md). Every lock
rejects *all* subsequent data.

## Consecutive times on one ray

The two values at `(j,0)` and `(j+1,1)` are
`a=x` and `b=x XOR (y OR z)`. Index a four-bit function by `2*a+b`.
Exactly 12 of 16 functions work under the same continuation requirement
(`moving`, `stationary`). The excluded masks 6, 7, 8, 9 are XOR, NAND,
AND and equality. For example, with the input at 205 and the low bit
of the seed on the left, the raw replay gives

| Pair accepted | Mask | p | Literal width | Seed | First break |
|---|---|---|---|---|---|
| 01 | 54 | 0 | 48 | 0x5d212a9c7f2a | 658 |
| 10 | a8 | 1 | 44 | 0xe972a9c7f2a | 655 |

`mounted` attaches this library to a chosen time on an existing orbit.
`selectedPair` uses the actual [Track singleton](../../track/singleton/README.md)
tap at a chosen command `k`. The first value is the contact bit.
The second is the next tick of the same speed-one ray. The stationary
alarm answers the selected function of the pair. Both values are
ordinary Rule 30 cells, and the initial row retains the original command
probes and periodic exteriors by `Edge.Selected.every` and `borders`.
This proves a truth function on unedited orbits. It does not assert
independent causal dependence on a later edit or measure two tag commands.

For a clock of base period `P`, the rank-`r` tap complements after
`P * 2^r` ticks. At rank at least one this number is even. If any pair
is absent for the next full period, its complement is also absent on
the first half. Every successive triple there must then have equal
first and last bits. Stepping by twos contradicts the complement at
the half period. Thus every pair occurs with starting time in
`[L, L + 2*P*2^r)` for every threshold `L` (`adjacent`, `recurrent`).
The same proof works on a subsampling stride dividing the half period
with even quotient (`spaced`). It leaves open protected visit times,
an evolving receiver, and authentication using additional signals.
`noDate` rules out a continuously enabled pair test on one such ray.

## Reproduction

```sh
lake build Rule30.WatchHeadCanalSoloTripleResult
make orbit_fast
python3 -m research watch_head_canal_solo_triple
python3 -m research watch_head_canal_solo_triple --prior 1 --mask 0xa8
python3 -m research watch_head_canal_solo_triple --certificate
python3 -m unittest discover -s tests -p 'test_watch_head_canal_solo_triple.py'
```

The replay samples one exact light cone per case. The tests compare
the scalar and automatically selected engines for all 256 combinations
of preparation and triple, using different eastern continuations.
The all-time claims and arbitrary continuations come from Lean.
