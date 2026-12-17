# A physical XOR scan on an unbounded register

On **every nonempty finite seed between blank tails**, sufficiently
high consecutive [carry rays](../front/README.md) support a recurring
controlled toggle. A pair of physical cells encodes the control. The
pulse traverses a clear interval and toggles the target exactly when
the control is high. A later gate uses the written bit as its control
at that same moving address, even when consecutive carry rays are far
apart.

A fixed schedule links these visits indefinitely. The first bit of
each new register is the XOR of the previous first two. On each branch
the remaining register undergoes an invertible change of coordinates.
Any finite string of scan inputs is realizable together with an
arbitrary initial control and arbitrary finite register contents after
the scan, apart from the computed leading bit.

The schedule identifies events in ordinary Rule 30 evolution. It
neither changes the state nor suppresses intervening gates. This is
a one-way computation. For each fixed starting launch its data stream
is eventually all zeros.

## A replay

Start with four adjacent ones at sites −3 through 0. Ray j denotes
cell j+t at tick t. The desired data string is 10110010 and the
initial control is one. The answer in each row becomes the control
in the next row.

| Launch | Control ray | Target ray | XOR | Write tick | Next launch |
|---:|---:|---:|:---:|---:|---:|
| 14,544 | −7 | −12 | 1 ⊕ 1 = 0 | 14,545 | 14,592 |
| 14,592 | −12 | −13 | 0 ⊕ 0 = 0 | 14,593 | 14,720 |
| 14,720 | −13 | −15 | 0 ⊕ 1 = 1 | 14,721 | 14,976 |
| 14,976 | −15 | −19 | 1 ⊕ 1 = 0 | 14,978 | 15,360 |
| 15,360 | −19 | −20 | 0 ⊕ 0 = 0 | 15,361 | 16,384 |
| 16,384 | −20 | −22 | 0 ⊕ 0 = 0 | 16,385 | 18,432 |
| 18,432 | −22 | −24 | 0 ⊕ 1 = 1 | 18,433 | 22,528 |
| 22,528 | −24 | −27 | 1 ⊕ 0 = 1 | 22,529 | 28,672 |

## Where the physical instruction comes from

Let P = p·2ⁱ for a fixed p > 0. At level i use J = rᵢ as the
control address and K = rᵢ₊₁ as the target, with J+1 strictly left
of the seed. At launch q, tick Pq, call the two raw bits D and R.
Everything strictly to the right of K repeats after 2P ticks. D
alternates, starting at zero. R complements after 2P ticks.

In the odd phase, look for the first nonzero pair to the right of K,
grouped as (K+1,K+2), (K+3,K+4), and so on. This search stops at
or before the pair containing J since D is high. Call the one-based
pair number τ. In the even phase all cells up to and including that
pair are blank. At every launch the pair therefore has OR equal to
D, and there are exactly 2τ−2 intervening cells, all blank.

For **any** row with such an interval, Rule 30 preserves the target
for the first τ−1 ticks and then XORs it with the OR of the pair.
This follows by shortening the interval by two cells per tick.
The OR travels unchanged. The bit at J can have closer physical copies,
so changing J in isolation need not change the gate. If τ exceeded P,
the target would survive two consecutive launches unchanged, contrary
to the complement after 2P. The raw result A = R ⊕ D thus appears no
later than the next launch.

## Return, reuse and nonlinear control

Let s be the target value at the first odd launch. From one launch
to the next the two leading raw bits obey

    D' = NOT D
    R' = A XOR s.

R' holds for τ ticks starting at the new launch. The value between
the first write and that return can vary. In particular, every odd
launch hands its signed output to the very next higher-level launch.

At every launch the third raw bit S simultaneously obeys

    S' = S XOR z XOR ((D XOR l) AND (R XOR m)).

The signs l, m and z are fixed per level. This uses the full mixed
derivative of the [register transition](../lag/README.md) at width two.
When D equals l the first step ignores R, and the second uses the
fresh R'. Across both steps the third bit becomes S XOR A XOR s XOR m.
Every combination of A, S and any finite number of higher bits occurs
in this consuming phase. The nonlinear rule is a statement about
valid launch states.

## Following the exact raw answer

For a handoff without a sign change, use the first higher launch at
least (4−s)P ticks after the current launch. Its number on the higher
clock is floor((q+5−s)/2). This timing rule uses the seed and level
alone. At that launch the raw value at K is A. For even q the delay
is four periods. For odd q it is three if s is one, five otherwise.

One can invert this timing rule for either desired incoming control D.
Given a terminal launch number at least five, double it and subtract
the indicated delay in periods. The resulting number is again at
least five and has parity D. Starting with the running XORs of the
desired data, this gives a backward compiler. The terminal launch can
itself be chosen to realize arbitrary further register contents.

The Lean invariant uses all rays from level i onward. At each fixed
offset from a launch, digit j in this list complements under an
increase of 2ʲ in the launch number. This supplies a unitriangular
bijection between the readings at any two offsets. At the selected
handoff the old leading bit is zero, and dropping it gives the next
level's register. For either fixed old control this is a bijection
on the tail, with both directions computable one finite prefix at
a time. The decoder is mathematical and requires the consumed control.

The launch number moves toward four whenever it changes. Eventually
it is constant, forcing the control to be constant and the incoming
data to be zero. The proof leaves open a return path from higher
addresses, flexible instruction choice, and an exact universal halt
test.

## Verification

Import [TransitLinkLimit](../../../Rule30/TransitLinkLimit.lean). The main
results in `Rule30.Transit.Link` are `unbounded`, `Level.cnot`,
`Level.held`, `Switch.available`, `Level.simulates`, `Level.undo`,
`Level.physical`, `Level.program` and `Level.eventually_blank`.

    make orbit_fast
    python3 -m research transit_link
    python3 -m unittest discover -s tests -p 'test_transit_link.py'

The replay checks complete strips with the native runner. The tests
exercise all eight nonlinear sign patterns, all binary data strings
of length through seven, and both branches on six-bit tails.
