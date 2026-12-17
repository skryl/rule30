# A selected lamp can cross arbitrary blank slots

[Carry](../pitch_carry/README.md) sends one of two real Pitch lamp columns to
the next slot. **Shadow** stores that bit three sites west of the pin.
It can keep it through any positive prescribed number of intervening
slots, then deliver it to the active pin. The physical carry packet and
the low pin are visible at each waiting boundary. In every waiting
slot both sampled columns stay dark through the entire Pitch front.
One ordinary Rule 30 orbit repeats the route, with independently chosen
control words and delays fixed at initialization.

There is room for one pending bit. [Pitch](../../penta/pitch/README.md) needs many
overlapping deliveries. An infinite sequence of strictly growing
delays can require a nonperiodic control tape. No universality claim
or fixed alarm follows here.

## The cell and the timing

In each active slot choose selector r and toggle t. The initial
register has the same two inputs as Carry. The active lamp value
is b AND (q = r), and the new carry is q XOR (b AND t).
For block k the pin is site −1−18k at tick 39k and a lamp
occupies that site at tick 39k+8.

During each intervening slot the 20-cell boundary register, read from
site −12−18k with the western cell low, is

    1605 + 256 × pending + 4096 × packet[new carry].

The shadow cell is site −4−18k. The carry packet starts at −18k and
the ordinary pin is zero. Phase 0 has packet 78 and phase 1 has
packet 238. Only three combinations of new carry and pending bit
can occur for fixed r and t. A pending high forces the new carry
to be r XOR t.

At size R ≥ 2 a slot takes D = 20R blocks. The active slot uses
its first D−10 blocks to issue the two lamp masks. It spends the
final ten blocks entering the waiting register. A waiting slot uses
D−5 blocks to hold the information and five to renew it or release
it. Through the first 15R blocks of every waiting slot all pins
read low. At local offsets 2 and 4 modulo 5 every lamp also reads low.
The internal phases within a waiting slot need not be the original
Tern phases. Only the boundary packets and the stated pin and lamp
behavior are guaranteed there.

## Which addresses work

For one chosen child take its source block k and its Pitch destination
slot k+N. If the current active slot is a, set the number of waiting
slots to k+N−a−1. The new pin appears at block D(k+N).
One can choose another child there, and so on.

* [Address](../../../Rule30/DrumPitchShadowAddress.lean) proves the exact
  recurrence for the chosen path. The tape depends on the dates,
  selectors and toggles, independently of the actual bit values.
* [Orbit](../../../Rule30/DrumPitchShadowOrbit.lean) proves an ultimately
  periodic western tail when the joint script eventually repeats.
  Any finite chain of affine dates has a periodic continuation.
  For the general infinite affine chain, the initial tape is
  computable from a computable schedule. Periodicity is unproved.
* [Transfer and child](../../../Rule30/DrumPitchShadow.lean) specialize the
  construction to the actual Pitch sample positions. The remaining
  children and any other pending records require additional storage.

## A physical test

At R = 2 and N = 2 choose block 4 in the initial slot, starting
with carry 0 and pin 1. Select column 4 and toggle the carry. The
sample is high at tick 164, site −73. It enters slot 6 at tick
9360, site −4321. In between, slots 1 through 5 have low pins
and the new carry 1. Their shadow cells are high at sites
−724, −1444, −2164, −2884 and −3604.

In separate runs, invert that one lamp or invert the shadow at any
one of the intervening boundaries. Each change suppresses delivery.
A shadow change also preserves the carry at delivery. The intervention
proofs are [local](../../../Rule30/DrumPitchShadowRoute.lean) and
[on actual spacetime positions](../../../Rule30/DrumPitchShadowTrial.lean).
The ordinary run has no such changes.

```sh
lake build Rule30.DrumPitchShadow
make orbit_fast
python -m research drum_pitch_shadow
python -m unittest discover -s tests -p test_drum_pitch_shadow.py -v
```

The example replays 240 blocks and independently tests the six
eligible high lamps and five shadow cells. Use `--ordinary-only` to
skip these diagnostic runs. Tests include every choice of input,
selector and toggle, two successive routes, and a Python reference.
