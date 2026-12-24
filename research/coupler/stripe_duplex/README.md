# Two sparse address lanes and one physical comparison

Put a high at site 29 + 12a on the first lane and another at
30 + 12b on the second, for any two nonnegative integers. Each high
changes one cell. The first arrival compares the two addresses. The
result determines how long the western head holds its position and
the distance between the end defects at the next two tests.

One raw tap at site t + 10 suffices to observe the delivery. Ignore
ticks 0 through 5. Its first high occurs at T = 12 + 6 min(a,b).
Two more bits at that same moving tap identify the result. The head
acts whether or not it is observed.

| Addresses | Tap at T + 1 | Tap at T + 3 | First repair after T | Site T + 8 after 4 ticks | Same site after 6 |
|---|---:|---:|---:|---:|---:|
| a < b | 1 | Either | 4 ticks | 1 | 1 |
| b < a | 0 | 1 | 6 ticks | 0 | 1 |
| a = b | 0 | 0 | 8 ticks | 0 | 0 |

Repair means the two fixed sites T + 7 and T + 8 first return
to `01`. On equality they still begin a `0000` instruction at T + 6.
At T + 4 on the two branches with the second lane present, the
instruction is already `00A0` where A is the first lane's bit at
the winning address. It uses the same [physical spacing update](../stripe_halo/README.md)
as the delayed OR.

## The row

Use the stationary alternating exterior high on even sites. Starting
at site 1 put `1000111010` followed by repeated `001010`. Reserve
the first twelve carrier cells. The next twelve cells hold address
zero, the next twelve address one and so on. A slot has the form

```text
001010 AB1010
```

The two bits are independent. A slot with neither bit high is
untouched carrier. For a capacity of n slots, end the patch at
R = 33 + 12n, a high where the alternating row would be low.
Every site east of R is alternating again. More than one slot
can be populated. Only the first nonempty slot matters for the
delivery described here.

At T the first and last defects relative to the exterior are
R − 8 sites apart. At T + 4 the distance is R − 4 exactly when
the second lane was present. At T + 6 it is R − 2 exactly on
equality. The same orbit continues to make interior spacing updates
at arbitrarily late times and depths. The proof certifies the first
delivery. It does not say later slots are read in order.

A second version continues the six-periodic carrier to the east
forever. With any finite set of lane marks this also uses fixed
periodic exteriors. If neither lane has a mark the raw tap stays
low at every tick from 6 onward. Recognizing an empty input by
waiting a fixed number of ticks would be invalid. This silence
claim applies to the unlimited carrier. A finite enclosure has a
physical end that can eventually influence the tap.

## Proof

* [Wire](../../../Rule30/CouplerStripeDuplexWire.lean) proves the
  pin locations, fixed endpoints and recurrence via the alternating
  enclosure. [Window](../../../Rule30/CouplerStripeDuplexWindow.lean)
  checks the six-tick conversion of the carrier and of each command.
* [Fuel](../../../Rule30/CouplerStripeDuplexFuel.lean) proves a
  two-tick transition between zeros and an incoming command. The
  head moves two cells east, the command two cells west. Four cells
  of separation are spent per transition. The proof allows any
  continuation behind the command.
* [Contact](../../../Rule30/CouplerStripeDuplexContact.lean) and
  [Ray](../../../Rule30/CouplerStripeDuplexRay.lean) prove first
  arrival and one-tap decoding. [Delay](../../../Rule30/CouplerStripeDuplexDelay.lean)
  and [Compare](../../../Rule30/CouplerStripeDuplexCompare.lean)
  prove autonomous repair and physical readback.
* [Action](../../../Rule30/CouplerStripeDuplexAction.lean) and
  [Result](../../../Rule30/CouplerStripeDuplexResult.lean)
  combine these on the same orbit. [Silence](../../../Rule30/CouplerStripeDuplexSilence.lean)
  proves the exact first report criterion on the unlimited carrier.

The loader sets two initial addresses. General autonomous rewriting
and another independent comparison on the resulting storage remain
open. This is a comparator and priority operation. It supplies no
universal halt signal.

## Replay

```sh
lake build Rule30.CouplerStripeDuplexResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_duplex
python3 -m research.coupler.stripe_duplex.coupler_stripe_duplex 64
```

The [replay](coupler_stripe_duplex.py) gives the detector only
the raw tap stream, then separately checks the head and both end
marks in full rows. AVX-512 gave the first high at tick 396 for
(64,65), (65,64) and (64,64), with delays 4, 6 and 8 respectively.
The tests include all 63 nonempty three-slot programs on both
exteriors. These finite checks are separate from the Lean proofs.
