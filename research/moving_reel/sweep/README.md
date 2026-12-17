# A physical second Rule 110 layer of arbitrary finite width

[MovingReel.neighboring](../../../Rule30/MovingReelSweep.lean) constructs a finite
Rule 30 patch on zero backgrounds for each word with at least five bits. Write
$F_i = R(w_i,w_{i+1},w_{i+2})$ and
$G_i = R(F_i,F_{i+1},F_{i+2})$, where $R$ is Rule 110. For a word of
length $n+4$, the unedited orbit gives all $n$ values of the second layer.

The [seven-site gate](../overview/README.md) emits $F_0$ at site −1 at tick 11.
At tick 80, the register at sites −30, −28, −27 reads $(1,F_0,1)$.
Subsequent register readings use the following schedule.

| Map count $m$ | Time | Sites | Values |
| --- | --- | --- | --- |
| $9+5k$ | $80+10296m$ | $(-30,-28,-27)-4752m$ | $F_k,F_{k+1},F_{k+2}$ |
| $10+5k$ | $80+10296m$ | $(-30,-28,-27)-4752m$ | $F_{k+1},F_{k+2},G_k$ |

The [sweep theorem](../../../Rule30/MovingReelSweep.lean) also accepts independent
input triples instead of overlapping ones. On the separate diagnostic
orbit, flipping only the tick-11 site −1 leaves all installations intact,
inverts the first member of the first triple and changes the first output
exactly when $F_1=F_2=1$. The intervention is absent from the computation.

## How the installation works

The 171 cells at −114 through 56 are the following fields with low bits
first. The first three input letters occur at 6, 3 and 0.

| Width | Data |
| --- | --- |
| 12 | `0xd5` |
| 78 | `0x149f50f299cc1ca22914` |
| 24 | `7234848` |
| 7 | `64*A + 8*B + C` |
| 50 | `0x1f1925df179d` |

[MovingReelLine](../../../Rule30/MovingReelLine.lean) checks that the two cells at
$-114+t,-113+t$ have a common trace for $0 ≤ t < 80$, including either
diagnostic choice. Inverting the western strip against this one fixed trace
loads an arbitrary continuation. [MovingReelHolly](../../../Rule30/MovingReelHolly.lean)
proves that the resulting phase of the [Holly register](../../../Rule30/HiddenTileHolly.lean)
at site −34 is 8 or 5 according to the actual emitted bit.

The western tape contains groups of five Holly maps for successive triples
starting with the **second** source triple. For one triple $(a,b,c)$, the
first four maps preserve two saved digits and set the last digit as follows.

```text
z ← a
z ← z OR (NOT c)
z ← z AND b
z ← z XOR c
```

Each map depends on a single raw letter. Together they compute $R(a,b,c)$.
The fifth map is fixed and sends $(u,v,z)$ to $(v,z,R(u,v,z))$.
[MovingReelLayers](../../../Rule30/MovingReelLayers.lean) checks the rolling register
and the exact map counts. [MovingReelStage](../../../Rule30/MovingReelStage.lean)
and [MovingReelSweep](../../../Rule30/MovingReelSweep.lean) convert this to physical
cells and clip the initial row to $[-114-75240(n+1),56]$.

The first result comes from the 15-tick gate. The remaining first-layer
values are computed in Holly from repeated source letters encoded in the
western tape. The construction does not retain a sequence of emissions
from a 15-tick sweep. The number of layers is fixed at two, and the width
determines the size of the finite installation. Autonomous reuse of a
whole generated row for arbitrarily many sweeps remains open.

## Replay

```sh
lake build Rule30.MovingReelSweep
make orbit_fast preload_fast
python3 -m research moving_reel_sweep 101101
python3 -m research moving_reel_sweep 101101 --diagnostic
python3 -m unittest discover -s tests -p 'test_moving_reel*.py'
```

The two replays read `1111 → 00` and `0111 → 10`. Both compare complete
physical register packets with the expected words on one Rule 30 orbit.
