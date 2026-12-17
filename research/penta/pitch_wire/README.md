# Pitch feedback with one holding bit per western site

[Pitch](../pitch/README.md) samples cell −18k − 1 at tick 39k + 8.
For D ≥ 3 and N ≥ 1 the sample selected by a fixed mask is needed
at block m = D(k+N). The destination is cell −18m − 1 at tick 39m.
[Wire.Train.all](../../../Rule30/PentaPitchWireLine.lean) proves delivery of
**every** selected bit and a low at every other block contact, with
no deadline or restriction on the source sequence.

The sampler, clock, holding bits and mirror here are external
finite-state machinery. They show exactly which local transfers
are sufficient. The construction still needs a physical way to read
and drive the corresponding sites on one ordinary Rule 30 orbit.

## The timing equation

The source film can be any sequence of rows. This includes a
continuous Rule 30 evolution, the case of [Wire.raw](../../../Rule30/PentaPitchWire.lean).
The auxiliary signal starts at the sending cell. It passes through
k intervals, 18 sites per interval, going east to site −1. Each
interval takes A = 21D − 39 ticks. The signal then takes a fixed
round trip of L = 21DN − 8 ticks on the east side, followed by
18m steps west at speed one.

    39k + 8 + Ak + L + 18m = 39m   exactly when m = D(k+N).

[Wire.wire](../../../Rule30/PentaPitchWireRun.lean) proves this first for an
unfolded shift. Its integer index n decreases by one on every tick.
A high enters at n = L + Ak. The receiving index is −18m. The proof
covers all pulses in flight, including the case of a high on every
source block.

## The smaller implementation

Place one holding bit at each anchor −18j − 1, j ≥ 0, and one
ordinary eastbound shift bit at each intervening site. All begin low.
Each bit of data in the western arm uses only one physical position.
On the mirror and westbound return arm the coordinate of n < L is

    x(n) = −1 + min(n, L−n).

Two distinct mirror indices at one site lie on opposite arms. The
return uses one more westbound bit at each negative site.

The [clock](../../../Rule30/PentaPitchWireTrain.lean) consists of markers with
39 phases. A marker moves one site west on each of its first 18 ticks
and stays put on the next 21. Its phase then wraps. Set P = 21D.
A marker with phase zero is present at anchor j exactly when

    t = 39j + 8 + Pq

for integer q. The initial train has spatial period 18P. The member
with q = 0 starts in phase 31 at site −1 and is distinguished by
one flag. There is at most one marker at each site. The flag
selects the one occasion on which that anchor samples the source.
The periodic mask is static, with the same value on the 18 sites of
each group.

Release the held bit when the marker passes. At the distinguished
pass OR it with the newly sampled value if the mask is on. A
released bit moves 18 sites east in 18 ticks. It then waits in
the adjacent anchor for its next release. The time difference
between the two releases is P − 39 = A. Since A ≥ 24, the bit
arrives in time.

[Train.held](../../../Rule30/PentaPitchWireHold.lean) checks this operation
even when other anchors are transmitting. The
[update](../../../Rule30/PentaPitchWireCell.lean) takes the current row, the
fixed mask, the mirror length and the previous state. No time or
block number is supplied. Its local state alphabet is independent
of D and N. D affects the initial clock pattern. The input length
N affects only the finite mirror. [Train.exact](../../../Rule30/PentaPitchWireTransfer.lean)
and [Train.equals](../../../Rule30/PentaPitchWireLine.lean) identify the
result with the unfolded shift at every required contact.
All these names lie under `Rule30.Penta.Pitch.Wire`.

## Replay

```sh
make preload_fast orbit_fast
python -m research penta_pitch_wire 3 1 1111111111
python -m research penta_pitch_wire 120 6 1011
python -m unittest discover -s tests -p test_penta_pitch_wire.py -v
```

The replay evolves the markers and all occupied positions tick by
tick. It compares against a separate unfolded shift and checks all
block contacts. The tests include adjacent highs at the minimum
stride, masked samples and silence. A physical slot check uses R = 6,
a high input and initial phase one. The measured cell at tick 476,
site −217, is copied through the clocked relay. The only enabled
offset is 12. It reaches site −38881 at tick 84240. This check uses
a real Rule 30 measurement as the wire input. The test ends at
delivery to the pin.
