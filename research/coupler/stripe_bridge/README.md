# Reading the retained sum through two adjacent moving sites

The first two writes on a pair of eastbound rays supply the two
[arithmetic repair decisions](../stripe_abacus/README.md). The same
rays then receive every higher counter tap in strict order, including
the taps still present after the eight-pair restoration. Each write
feeds another physical gate one tick later. At any crossing the old
target is a Boolean function of all the earlier strand results. Its
truth table has odd weight, so every earlier result is essential.

The number of crossings can be as large as desired by increasing
the initial precision. The [generated input](../stripe_forge/README.md)
also has arbitrarily late changes of physical spacing. The proof
identifies which early writes control repairs. It leaves open how to
make all later writes direct further repairs, or to replenish the
stream of operands indefinitely on one run.

## Four rays from contact

Use the collision as time zero and the last intact high before the
two-cell head as site zero. Ray r at tick t means site t+r. If L is
the offset of counter tap k, put

```text
t = floor((L−1)/2)
r = (L−1) mod 2
j = t + 2 + r
```

These formulas identify events already present in Rule 30. No clock
actuates the writes. The local neighborhood at tick t has entries
A, 0, B on sites j through j+2. B is the incoming register bit.
One tick later the middle site holds C = A XOR B. Its western
neighbor at j is now zero too. Consequently the next gate sees
D, 0, C on sites j−1 through j+1 and writes D XOR C at tick t+2.

C is a write on ray 2 or 3. Its immediate successor is on ray 0 or 1.
The first C is the low bit of the sum. The second C is the complement
of the second bit. It equals the actual switch pin when the first
repair finishes on either branch.

| Tap k | Offset L | Crossing t | First write tick | Ray | Second write tick |
|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 1 | 2 | 2 | 3 |
| 1 | 8 | 3 | 4 | 3 | 5 |
| 2 | 29 | 14 | 15 | 2 | 16 |
| 3 | 400 | 199 | 200 | 3 | 201 |
| 4 | 87,867 | 43,933 | 43,934 | 2 | 43,935 |

The first two offsets are checked directly in Lean. The replay
checks all five by locating the first differences in the counter
orbit. The general proof uses symbolic offsets. Every k ≥ 3
crosses strictly after restoration, which always occurs by tick 53.

## Two distinct tests

**Change the incoming bit.** At fixed distance B, add 2^k to the
input phase operand. All earlier strand results, both old targets
and both guards at the new crossing agree. The first difference in
the physical rows travels west through the incoming pin, then the
new write, then its immediate successor. For every k ≥ 3 the two
runs already completed the same eight-pair repair at the same time.

**Change one earlier result.** Hold today's incoming bit fixed at
either requested value. For each earlier index i < k there are two
inputs with the same previous results except at i and with different
old target and new result at k. This compares whole logical inputs.
The initial rows can differ in many cells. It establishes a functional
dependence on the history. It does not isolate a causal path from an
individual earlier write by editing that cell.

The proof uses the [raw counter](../../../Rule30/RawCounter.lean).
The history samples each tap at its own time. Shifting the initial
phase by 2^i still flips write i and preserves all preceding writes.
Thus the lower history runs over every bit string once per phase
cycle. Reordering the raw target truth table by these histories
preserves its odd weight. Ignoring any earlier argument would pair
all the ones and give even weight. A separate inversion theorem
recovers the complete modular sum using only the write history and
the precision. Extracting that history uses the tap indices above.

## Verification

[Passage](../../../Rule30/CouplerStripeBridgePassage.lean) and
[Crossing](../../../Rule30/CouplerStripeBridgeCrossing.lean) prove
the order, both guards and both writes.
[Repair](../../../Rule30/CouplerStripeBridgeRepair.lean) identifies
the first two controls.
[History](../../../Rule30/CouplerStripeBridgeHistory.lean),
[Fit](../../../Rule30/CouplerStripeBridgeFit.lean),
[Mixed](../../../Rule30/CouplerStripeBridgeMixed.lean) and
[Phase](../../../Rule30/CouplerStripeBridgePhase.lean) give inversion
and parity. [Machine](../../../Rule30/CouplerStripeBridgeMachine.lean),
[Depend](../../../Rule30/CouplerStripeBridgeDepend.lean) and
[Front](../../../Rule30/CouplerStripeBridgeFront.lean) prove the
two distinct tests on actual orbits.
[Result](../../../Rule30/CouplerStripeBridgeResult.lean) gives the
arbitrarily late crossing theorem.

```sh
lake build Rule30.CouplerStripeBridgeResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_bridge
python3 -m research.coupler.stripe_bridge.coupler_stripe_bridge --width 5 --distance 3
```

The [replay](coupler_stripe_bridge.py) uses the direct loaded prefix.
It verifies a full recurrence of that finite counter prefix before
skipping whole periods during input preparation. It then runs the
actual collision on ordinary rows with the two alternating exteriors.
AVX-512 passed all 32 five-bit input histories at distance three.
The old-target truth tables had weights 1, 1, 3, 3 and 5. These
finite measurements are separate from the proof for every precision.
