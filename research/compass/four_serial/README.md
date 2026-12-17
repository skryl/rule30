# Serial access and recurring conditional writes

One column of a Rule 30 space-time diagram suffices to recover an
arbitrarily wide word from the [signed register](../four_signed/README.md).
Each round reads three literal bits, computes two conditional writes,
restores the program and reads the modified data again. Four consecutive
rounds feed a changed bit straight into a larger operation. The same
orbit supports this handoff at arbitrarily large addresses.

The register has a restricted instruction set. Its update is conjugate
to a fixed increment on each prefix. The gates below describe actual
changes of stored cells. The serial readings let an observer predict
those changes. This does not establish a separate wire carrying the
observations back into the controller, an independently programmable
memory address or a general simulation of a universal machine.

## Addresses and access

Use the signed register's rank-zero row as a reference. It has a left
period of 155, 54 controller cells and a blank right exterior. Ray j
means physical site j + t at tick t. Its update is XOR with the OR of
the two rays immediately to its right.

For address i, take Pᵢ = 8192 × 2ⁱ. Compare the reference row with its
moving frame after Pᵢ ticks. The rightmost difference is at ray −dᵢ.

* A check of 20 residues modulo 310 on the periodic rail ensures a
  difference. The dᵢ are strictly increasing, with i < dᵢ ≤ Pᵢ + 12.
  A first difference survives at exactly its ray. Doubling the time
  cancels that difference and preserves agreement to its right.
* At launch nPᵢ, the next w taps are rays −dᵢ through −dᵢ₊w₋₁, with
  gaps allowed. Their raw values form one view of the word. The serial
  view samples **one physical site** nPᵢ at delays dᵢ through dᵢ₊w₋₁.
  Each view is a bijection from n modulo 2ʷ to w independent bits.
  The station moves to a new location between launches.
* To encode any requested view, begin with n = 0. At bit k, add 2ᵏ if
  that bit differs. This flips the bit in question and preserves all
  lower bits. Copy the reference frame at nPᵢ on rays strictly right
  of −dᵢ₊w. **All remaining cells are unrestricted.** Keeping the
  original exterior gives a finite input between fixed periods.

Every subsequent Pᵢ ticks advance n by one. The spacers in the loaded
region are part of the encoding. Their values remain correct for the
new phase at every launch. All deeper cells are recoverable by the
mathematical inverse of the moving-frame update.

## Repeated decisions

Take a round of length Dᵢ = 5Pᵢ. Its first three serial samples arrive
before the next round. Call the three raw input cells A, B, C and let
u, v denote either their first two raw bits or their first two serial
samples, with calibration chosen for that view. At every round

    A′ = NOT A
    B′ = B XOR [u = select]
    C′ = C XOR inverted XOR [(u, v) = pair].

The three constants depend only on the address and view. The B toggle
changes between the two phases modulo two. The C toggle has odd parity
over the four phases modulo four, hence exactly one exceptional input
pair. The proof works for every depth. Because five is odd, every w-bit
word occurs in every block of 2ʷ rounds in either view.

After four rounds A and B have returned and C is complemented. If the
starting phase is a multiple of four, the new C is the actual A for
address i + 2, at the same ray and tick. It selects whether the next
higher B changes over the following four lower rounds. An arbitrary
loaded record reaches such an alignment in at most three rounds. The
reference row is aligned at every depth.

For example, at address zero the raw taps are at distances 2, 8, 9,
13 and 15. Both address zero and address two use raw controls
`select = 0`, `pair = 00`, `inverted = false`. Their serial controls
are `select = 1`, `pair = 10`, `inverted = false`.

| Tick | Raw five bits | Serial samples | Next higher write |
| ---: | --- | --- | --- |
| 0 | 00101 | 10000 | Third bit 1 leaves fourth unchanged |
| 163840 | 00001 | 10100 | Third bit 0 toggles fourth |
| 327680 | 00110 | 10010 | Third bit 1 leaves fourth unchanged |
| 491520 | 00010 | 10111 | Third bit 0 toggles fourth |

## Testing a whole prefix and a signed value

A stationary test inspects sites −10 through 8 each tick. It reports
if the first ten cells are absent from the ten legal phases of the
reference rail, or if the nine-site marker accompanies a rail other
than phase zero. With the original controller at nonnegative sites,
silence through t is equivalent to initial agreement with the reference
on **every site from −10 − t rightward**. It reports eventually exactly
when there is any initial difference. A first difference at depth d
produces its first report at max(0, d − 10).

On a loaded record with dᵢ₊w > 10 this tests phase zero modulo 2ʷ by
watching through dᵢ₊w − 11. On a signed input (3, 4z) the controller
starts at 8192z. Using that site as the origin, the serial view recovers
z modulo 2ʷ for every w, including for negative z. The stationary test
reports eventually exactly for z ≠ 0. When |z| = 2ⁱ times an odd number,
the first report is at max(0, dᵢ − 10). The original **fixed** detector
at world sites 0 through 8 on this same row still reports precisely when
8192z + t = 0. These are different tests with distinct origins.

## Reproduction

```sh
make orbit_fast preload_fast
python3 -m research compass_four_serial 00101 --rounds 12
python3 -m unittest discover -s tests -p test_compass_four_serial.py
lake build Rule30.CompassFourSignedScan
```

The Python replay samples physical space-time windows on one native
orbit. A separate packed calculation calibrates the taps. The tests
check all five-bit inputs, arbitrary suffix examples, every control
combination, nested handoffs and signed entries. The infinite claims
follow from the Lean results below, relative to
`Rule30.Rotor.Front.Pair.Compass.Four.Signed`.

| File | Key results |
| --- | --- |
| [CompassFourScreen](../../../Rule30/CompassFourScreen.lean) | `Screen.first`, `through`, `detects`, `repeated` |
| [CompassFourSignedCarry](../../../Rule30/CompassFourSignedCarry.lean) | `Scan.edge`, `grows`, `digit`, `odd` |
| [CompassFourViews](../../../Rule30/CompassFourViews.lean) | `Scan.distance.bounds`, `View.realizes`, `View.recover` |
| [CompassFourRecord](../../../Rule30/CompassFourRecord.lean) | `Scan.store.literal`, `finite`, `read`, `Record.after`, `Record.read`, `Record.clear` |
| [CompassFourSerialLogic](../../../Rule30/CompassFourSerialLogic.lean), [CompassFourSerialGate](../../../Rule30/CompassFourSerialGate.lean) | `Scan.change.third`, `deadline`, `Record.physical`, `Record.transaction` |
| [CompassFourHandoff](../../../Rule30/CompassFourHandoff.lean) | `Scan.Record.covers`, `reversible`, `align`, `handoff`, `unlimited` |
| [CompassFourSignedScan](../../../Rule30/CompassFourSignedScan.lean) | `Scan.slots.record`, `read`, `first`, `detects`, `combined` |
