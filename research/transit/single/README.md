# One stationary column reads the Compass counter

The [protected two-register machine](../../compass/four_alarm/README.md) runs
unchanged. Watch **physical site 7** from tick zero onward. A sliding
window of eight readings reports if it contains anything other than one
zero. There is a report exactly when the initial pair (X,Y) differs
from (1,0). The detector has no clock input, data-dependent address
or deadline.

For X = 1 and Y = 4n an even simpler test works. Look for a **one
followed eight ticks later by a zero**, with no restrictions between
them. This single temporal pattern appears exactly when n is positive.
Its first occurrence can be arbitrarily late. Both tests concern the
initial value. The physical counter keeps running. There is no proof
of a branch from the detector into its future instructions.

## Why one site suffices

On the zero run the column is `11110111` repeated. Every four ticks
the [locked word](../../../Rule30/WatchedSafe.lean) is in one of 30 prefix
classes. Its low nibble alternates between 2 and 5. The
[column proof](../../../Rule30/TransitSingleClock.lean) checks each class in
Lean's kernel. The four ticks give `1111` on 2 and `0111` on 5.

Take n = 2ⁱ(2m+1). Let L be the distance of the i-th carry ray from
site 0. Its initial bit is the rightmost difference from the zero run.
Rule 30 carries this difference to the right at unit speed. The
column first differs at tick **L + 7**. Until then every complete
window is clean. At that tick the new sample differs from the one it
replaced eight ticks earlier, so the window contains either no zeros
or two. The same tick completes the first unequal pair eight apart.
Since L exceeds i, neither test admits a uniform deadline.

If the changed sample is zero, a one followed eight ticks later by
a zero has just occurred. Otherwise the latest eight samples are all
high. In the absence of the pattern, every high forces another high
eight ticks later. The entire column would then stay high. Rule 30
would force its left neighbor permanently low, the next neighbor high,
and so on. This contradicts the protected, alternating-in-time column
at physical site −7 in the unshifted zero orbit.
[The formal proof](../../../Rule30/TransitSingleTrail.lean) accounts for the
translation by 8192n cells. It proves eventual detection even in this
second case, without asserting an exact first time for the falling pair.

For a different starting low state, the first eight samples already
violate the window condition. A [finite check](../../../Rule30/TransitSingleWindow.lean)
covers all 16 assignments to the four raw bits. It needs no information
about the negative rays, which lie outside those eight light cones.

## Replay

~~~bash
python3 -m research transit_single 1 8 --ticks 23
python3 -m unittest discover -s tests -p test_transit_single.py
lake build Rule30.TransitSingleWindow
~~~

| X | Y | First 24 readings | First invalid window ends |
| ---: | ---: | --- | ---: |
| 1 | 0 | `111101111111011111110111` | Never |
| 1 | 8 | `111101111111000111001100` | 13 |
| 1 | 16 | `111101111111011101011010` | 16 |
| 2 | 0 | `110110001011100101001111` | 7 |

The [replay](transit_single.py) reports completion times. A missing
event in a finite replay certifies only the displayed interval.
In Lean the windows and pairs are indexed by **start** time.
The main theorems under
`Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single`
are `pair`, `window`, `first`, `detects` and `unbounded`.
