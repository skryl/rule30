# Common backgrounds for any finite number of feedback turns

Use the [Bridge program](../holly_bridge/README.md) **(01, 1, ε)**
with two initial decisions and any sequence of older d00 blocks.
Choose any nonnegative number r of additional feedback turns.
[Fixed.fixed](../../../Rule30/HiddenTileHollyBridgeFixed.lean) gives one
encoding for all these tapes. The two periodic exteriors are
independent of the input, its length and r. Their periods are
101 on the west and one blank cell on the east.

For n older blocks, put L = 2 + 3n and N = L + 4 + r.
Use one ordinary orbit from the initial row.

1. Sites 73 and 78 are the initial pair. Changing these two bits
   changes no other site for fixed blocks and r.
2. The generated suffix passes every original block and returns
   on turn L. Every source head is physically readable through
   turn N−1. On input 11 the cycle 011 → 11 → 101 → 011 can
   execute as many times as requested.
3. At turn N the last packet is released eastward. Every possible
   halt for this program and input family has already been
   reached by L+4. The remaining run uses no further control.
4. The short spatial detector occurs on precisely the empty
   turns through N. Its existence is equivalent to source
   halting. The [long detector](../holly_serial/README.md)
   gives one final event at 1,121 + 69,537N exactly on a
   halting tape. Neither detector can fire later.

## Which part of the infinite run is reproduced

[Serial.sameCone](../../../Rule30/HiddenTileHollySerialCone.lean) gives
pointwise agreement with the continuing [Bridge](../holly_bridge/README.md)
at every site j and tick t satisfying

    j − t ≥ −54,088 − 69,537N.

The region includes the entire short spatial alarm strip at
every scheduled launch, the two writes and every crossing.
After the release the finite version leaves the period-101
clock running forever. The live computation in the continuing
version executes the three source rules forever. Its western
exterior may depend on the list of older blocks. The result
here covers any chosen finite depth of that physical feedback
with the same exterior across all inputs. It also proves the
halting answer on the entire subsequent infinite orbit.

The initial patch occupies at most 12,482 + 709,278N sites.
For one older block with no extra turns the exact patch runs
from −6,395,813 through 83.

## One-cell test during the wait

Start with 11 and flip site 2375 once during any older block j.
On this separate diagnostic run, a zero d keeps only the
second write, while a one keeps only the first. The first empty
turn K is L+1 or L+4 respectively.
[Fixed.emptyAt](../../../Rule30/HiddenTileHollyBridgeFixedChange.lean)
proves the short word occurs precisely on turns K through N.
[Fixed.difference](../../../Rule30/HiddenTileHollyBridgeFixedPulse.lean)
compares the two clocks on all ticks. They differ only at the
missing highs at 1,447 + 69,537k for K ≤ k ≤ N. After that they
agree forever. The final word occurs once, on turn N.

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_fixed 11 1 --flip 0 --full
python3 -m research hidden_tile_holly_fixed 01 ''
HOLLY_FIXED_FULL=1 python3 -m unittest discover -s tests -p test_hidden_tile_holly_fixed.py -v
lake build Rule30.HiddenTileHollyBridgeFixedPulse
~~~

The [replay](hidden_tile_holly_fixed.py) uses a finite light
cone by default. The full option computes the whole patch
and checks one extra period of its background. The
[tests](../../../tests/python/hidden_tile/test_hidden_tile_holly_fixed.py) include the two
literal input sites and the last two cycles of clock recovery.
The source family still holds only two independent pending
write decisions.
