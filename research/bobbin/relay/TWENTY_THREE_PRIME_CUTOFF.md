# A live threshold controls a write at a fixed tick

Let S be a weighted sum of Boolean formulas plus the number of high
inputs on a list of literal cells. One raw Rule 30 cell gives **[S ≥ k]**
at a location and tick set before launch. The cutoff k can be any
integer from 0 through 32. The score itself can be arbitrarily large.

For cutoffs through eight, supply two extra input bits d and e. Each
has its own site in the initial row. At a prescribed tick t, three
adjacent sites z, z+1 and z+2 hold

```
¬e, ¬d, ¬[S ≥ k].
```

The Rule 30 update at z+1 therefore writes
**e XOR (d AND [S ≥ k])**. In a separate diagnostic, reversing the
generated control at tick t changes that write exactly when d is high.
The ordinary result uses a single unchanged orbit.

The score and both extra inputs are live. The layout uses only
constants and positive literal copies between two zero exteriors.
The cutoff range is finite. This terminal consumes the pulse encoding
without restoring a continuation. Its scheduled output is an external
reading and supplies no intrinsic halt test.

## Reproduce

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_cutoff
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_cutoff --flip
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_cutoff --term '~x' 2 --bit x 0 --inputs 1 --cutoff 2 --enable 1 --operand 1
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_cutoff --mode wide --inputs 111111111111111111111111111111111 --cutoff 32
RULE30_PRIME_CUTOFF=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_cutoff
```

The default case has inputs 1101, cutoff 3, d = 1 and e = 0. The
20,023-cell board uses three spacers. The AVX-512 run gives 100 at
tick 12,509 starting at −7,513, then 1 at tick 12,510 at −7,512.
The intervention changes that last bit to 0.

## How the field sees the score

The [unscaled tally](TWENTY_THREE_PRIME_CASCADE.md) delivers S above
baseline J at ray N, starting in label two. Insert p copies of tile
word `02`, each adding three pulses and retaining that label. Tiles
`200` then convert the label to the false carry and add three more.
The [thirty-state entrance](../logic_return/Prime.md) supplies another
973 pulses and an exact 2,100-trit marker M. At ray R and time T
on the two-tick-shifted row we get

```
R = N + 48p + 18,886
T = 12(J + 3p + 976) − 2
history from T = Q^S M
Q = 200212201220
```

Each of the following fields has a reverse clock trajectory. B is the
reference word at the end of the quiet preparation. Let F apply Q to
the field for twelve ticks. Use F⁻⁽ᵏ⁺ˢ⁾B at T. The installer accounts for
the earlier common clock as well. The observation date is T+12(k+s)+a.

| Mode | Width | s | a | Maximum k | Reference B, low bit first toward the west |
| --- | ---: | ---: | ---: | ---: | --- |
| wide | 28 | 2 | 1 | 32 | 0x8830c82 |
| coupled | 24 | 2 | 8 | 20 | 0x1d7d50 |
| isolated | 27 | 3 | 6 | 16 | 0x37ed87a |
| gate | 29 | 1 | 7 | 8 | 0x91e15b0 or 0x11e15b0 |

For S ≤ k+s set i = k+s−S. The marker starts with the field in
F⁻ⁱB. Apply just its first 12i+a trits. For S > k+s the quiet clock
runs throughout the observation interval, giving B after the full
periods and then the first a ticks of Q. All cases with i ≤ s and
all late markers represent S ≥ k. Verifying the largest k covers every
smaller cutoff by restricting the range of i. This is the reason a
finite calculation suffices for an unbounded incoming count.

The wide and isolated modes give the comparison on the last ray.
An adjacent zero in isolated mode makes that bit the sole control of
the next target update. In coupled mode two raw neighbors have OR
equal to [S < k]. The target bit starts that tick high and therefore
writes the comparison one tick later. Each of these three modes can
also substitute a single input e at the last initial site, in which
case the output gains the XOR of e and the reported polarity.

## Two independently writable operands

In gate mode the two references use the same low 27 bits. Under F
both return after 4,096 periods. In every phase, adding at most
53 spacers makes the actual initial suffixes agree through bit 26,
differ at bit 27 in the desired orientation, and hold zero at bit 28.
This aligns the initially reversed field with positive literal cells
despite the potentially large common clock. Position 27 takes d and
position 28 takes e. Since the first differing ray stays different
under every ordinary tick, e toggles the last computed cell alone
within the field.

With L compact count inputs and formula cost W from the
[weighted tally](TWENTY_THREE_PRIME_TALLY.md), the full gated row
occupies at most 21,495 + 12,940W + 232L cells. Its control tick is
at most 13,745 + 9,144W + 156L. The write follows one tick later.

## Search and proofs

The search packs independent reference words into SIMD lanes and
uses the existing Rule 30 shrinking kernel. These commands recover
all four references with the indicated terminal shapes.

```sh
c++ -O3 -std=c++20 research/bobbin/relay/prime_cutoff.cpp -o /tmp/prime-cutoff
for mode in wide coupled isolated gate; do /tmp/prime-cutoff "$mode"; done
```

The Lean prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoff`.
The namespace ends in `SixPulse.Command.Cutoff`.

| Modules | Main results |
| --- | --- |
| Clock, Read, Data | `Terminal.Works.read` and `Terminal.passes` cover every count. The kernel checks the fields against the established M. |
| Channel, Pad, Board, Orbit, Normal | `channel`, `padded`, `Kit.projection`, `Kit.target`, `Kit.normal` connect the raw field to the source and the finite initial row. |
| Threshold, Isolated | `Kit.threshold`, `Kit.coupledWrite`, `Kit.isolatedWrite`, `Kit.force` prove the three wider terminals and the single-control diagnostic. |
| Duplex, Wheel, Cycle, Range, Link | `Duplex.checked`, `Wheel.checked` inside Duplex, `Duplex.align` and `Duplex.tune` certify the two gate variants and the full calibration cycle. |
| Layout, Projection, Gate | `Duplex.inputs`, `budget`, `frames`, `projection`, `signals`, `gate`, `force` give the positive literal layout, the physical write and the diagnostic. |
