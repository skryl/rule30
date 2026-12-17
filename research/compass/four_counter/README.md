# A recurring controller with an unbounded register

The [four-bit program](../four/README.md) with key `4111` and two
blank exteriors has an exact interpretation on **one unbounded
register Y and one four-state register X**. Every pair with
X in 0 through 3 and Y a natural number has a finite encoding.
Running Rule 30 for 512 ticks converts that encoding into the
entire encoding of the next pair, translated by 512 sites.

| Current state | Next X, modulo 4 | Next Y |
| --- | --- | --- |
| X = 0 | 1 | Y + 1 |
| X = 2 | 3 | Toggle the low bit |
| X odd and Y even | X + 1 | Y |
| X odd and Y odd | X − 1 | Y |

For example, the orbit through (1, 0) begins

    (1,0) (2,0) (3,1) (2,1) (3,0) (0,0) (1,1) (0,1) (1,2)

Y can decrease by one. At each eight-round return Y has increased
by two and X has returned to its previous value. **Every pair
appears exactly once** on the orbit starting from (1, 0). The
pair determines its position in that orbit. This is a restricted
counter whose transition depends only on X and the parity of Y.
It gives no general conditional decrement or zero test.

## Encoding

A ray j at tick t is physical site j + t. In this frame, a single
Rule 30 step toggles each bit by the OR of the next two to its right.
Start the base orbit from the 54 cells of key `4111` with DBAC =
1000. All other cells are zero. To encode (X,Y) find the entry p
in the table below, then take the row at round

    rank = 8 floor(Y/2) + p

and translate it left by 512 × rank sites. The patch lies on
rays −1024 × rank through 53. Everything else is still blank.
Each transition increases rank by one. Thus translating the advancing
frame back to the origin produces exactly the next encoding, including
every storage bit outside the four-bit circuit.

| X | p for even Y | p for odd Y |
| ---: | ---: | ---: |
| 0 | 5 | 7 |
| 1 | 0 | 6 |
| 2 | 1 | 3 |
| 3 | 4 | 2 |

## Decoding from one row

Rays 5, 4, 1, 0 contain D, B, A, C. They give X = D + 2A,
Y modulo 4 = B + 2C, and the phase r = p(X,B) + 8C within a
group of 16 rounds. Any further precision w needs w more rays.
The observer receives **neither the input nor the elapsed time**.

For each i define ray j(i) as the rightmost negative ray carrying
a one on the base orbit after 2^i groups. The first six are
−2, −5, −6, −8, −11, −13 in a direct replay. Existence holds
for all i. The leftmost one of the base seed advances left by
one physical site per tick. After 2^i groups it has reached
ray 2 − 16384 × 2^i. The controller and its entire right side
have already returned. Consequently a rightmost difference
from the initial row exists at some negative ray.

A rightmost difference stays on its ray forever. An offset
of 2^i groups flips the bit on j(i), preserving every bit to
its right, at every phase of the group. Applying that offset
twice cancels the flip, so j(i+1) is strictly farther left.

Use a fixed table of the values at j(i) during the first 2^i
groups of the base orbit. Start with m = 0. For i from zero to
w − 1 compare the observed bit at j(i) with its table entry at
group m, phase r. If different, add 2^i to m. The flip law
proves inductively that m recovers the group index modulo 2^w.
Return 4m + B + 2C to read Y modulo 4 × 2^w.

This is an external decoder with a finite calibration for each
requested precision. On the physical orbit the actual parity
bit changes the direction of X at odd X. In contrast, for any i
the inputs (X,0) and (X,4 × 2^i) agree on every ray from −i
rightward at **all ticks**, even between controller returns.
No fixed set of these moving rays can test whether the initial
Y is zero. An autonomous test of deep data must reach farther
left or change its frame of observation.

## Verification

```sh
make orbit_fast
python3 -m research compass_four_counter 0 3 --rounds 32 --width 4
python3 -m unittest discover -s tests -p test_compass_four_counter.py
lake build Rule30.CompassFourRead
```

The Python calibration evolves an exact moving window using packed
integers. The replay installs the entire finite patch and uses
`orbits.sample` to sample ordinary Rule 30. The tests check the
full finite encoding after a transition, recovery through wraparound,
and separation at intermediate ticks.

Lean names are relative to `Rule30.Rotor.Front.Pair.Compass.Four`.

| Source | Result |
| --- | --- |
| [CompassFourMemory](../../../Rule30/CompassFourMemory.lean) | `Memory.fresh`, `Memory.carry` and `Memory.decode` establish storage for **every** four-bit program on blank exteriors. |
| [CompassFourCounter](../../../Rule30/CompassFourCounter.lean) | `Counter.arithmetic`, `Counter.install.blank`, `Counter.forever` and `Counter.registers` give the unbounded transition, finite encoding, whole-row invariant and raw feedback bits. |
| [CompassFourRead](../../../Rule30/CompassFourRead.lean) | `Counter.recover`, `Counter.observe.locality`, `Counter.visits`, `Counter.growth`, `Counter.separate` and `Counter.no_local_zero` prove the decoder, coverage, growth and limits of the fixed moving controller. |
