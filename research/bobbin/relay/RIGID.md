# Why change the counter encoding?

The [seven-trit counter](RAIL_COUNT.md) encodes i by i+1 copies of
0212020 followed by a hot marker, with arbitrary trits below it.
For this encoding the change between two large counts is fixed by
the width and the number of scans. The [15-trit counter](FIFTEEN.md)
allows two different changes at the same cost.

Suppose a cut at ray a holds i. After d inverse scans a cut at a+w
holds j. The [transport law](../../../Rule30/BobbinRelayRailCountLaw.lean)
gives a sufficient condition and an exact equation for any raw tape.

```text
7(i+1) ≥ d + 5 floor(w/2) + 80
7(j+1) ≥     5 floor(w/2) + 80
──────────────────────────────
28j + 4d = 28i + w
```

At width 60 and depth 8, every transfer satisfying the two bounds
increments by one. A reset to zero falls outside the bounds. At fixed
w and d, arbitrarily large input and output counts eventually satisfy
both bounds. One cannot use different command bits to choose HOLD
or INC on such inputs with this marker.

There is also an [independent uniqueness result](../../../Rule30/BobbinRelayRailCountRigid.lean).
Start with identical rays below a, allow different raw commands of width
w, and observe both outputs at the same scan depth. For w ≥ 1, if
7(min(i,j)+1) ≥ 5 floor((w−1)/2)+2 for the two output counts i and j,
the entire commands coincide and the outputs agree. At w = 60 it
suffices that both outputs are at least 20.

## Proof idea

1. A [finite carry check](../../../Rule30/BobbinRelayRailCountForce.lean)
   handles all 16 four-cell windows, every cycle phase and every
   incoming carry. Six consecutive matching trits determine the trit
   two rays earlier and three scans later.
2. [Peeling](../../../Rule30/BobbinRelayRailCountPeel.lean) uses five
   trits of height per two rays. Long observed profiles therefore force
   the raw bits of the command from the known incoming side.
3. [Alignment](../../../Rule30/BobbinRelayRailCountAlign.lean) fixes the
   possible phase. On [reference stock](../../../Rule30/BobbinRelayRailCountStockShift.lean)
   four extra rays pay for one scan and 28 extra rays add one pulse.
   The [remaining 14-ray case](../../../Rule30/BobbinRelayRailCountHalf.lean)
   returns the cycle but cannot pass the marker.
4. Compare an arbitrary successful command to the reference using
   uniqueness. This yields the exact equation without assuming that
   the input already lies on the reference stock.

The result concerns this particular vertical profile and marker. It
permits changes of timing, small outputs, other encodings and other
physical constructions.
