# Repeated storage and deletion in the leading halving rounds

Take any eight-rule payload `P`, word `w` and nonnegative integers
`d,m` with `len(w) = 2^d m`. One ordinary Rule 30 orbit realizes
all generation boundaries from 0 through `2d+2` inclusive. This gives
arbitrarily many complete halving rounds. For odd `m`, the last
round reaches the first switch to source phase four.

Each generation is evaluated in parallel. Each source letter has a
fixed allocation. Its physical data registers recur, and a western
collision removes the contents of a slot when the source discards
it. The construction does not yet carry out the variable-length
substitution after the switch, a serial pop-and-append schedule or
a fixed halt alarm. The number of rounds and the spatial allocation
are chosen before launch. No operation depends on knowing future
payload values.

## The physical row

Write `C(k) = 51 + 84 k`, `H = C(2d+2)` and `B = 2 H + 56`.
There are twelve lanes of width B per source letter. Their positions
are numbered from zero. Lane r of letter i has origin

    z = B (12 i + r + 1) - 40.

At time zero its only variable bit is at z. This is one exactly for
`r = 2 + w[i]`. The eight bits at the origins of lanes 2 through 9
are the raw one-hot source input. Outside the whole patch the row
is zero. Changing one letter changes precisely two cells.

Use relative position j for the physical site `z + j - t` at time t.
In these coordinates Rule 30 reads j−2, j−1 and j. A quiet western
half-line makes each finite prefix evolve independently. With a
single one at j=0, the 40-bit prefix at C(k), packed low bit first,
alternates between `0x66ef4b967b` and `0xfa4f4b967b`. With zero it
stays zero. The observations at offsets 3, 31 and 39 are respectively
`110` and `101` for a live one and `000` for zero. Thus the bit at
offset 3 is common to both banks. At every live transfer, resetting
only that high at the boundary suppresses all three next readings.
This separate test of causal dependence never operates the circuit.

For slot i, h is the number of trailing binary zeros in i, capped
at d+1. At i=0 take h=d+1. One fixed impulse is prepared at
`T = C(2h+1)` and relative site −16, surrounded by western zeros.
The entire preparation depends only on the structural slot number
and depth. Index the western sites −1, −2, … by n=0,1,…. To move
one step back from a target y, set `x[0]=x[1]=0` and

    x[n+2] = y[n] XOR (x[n+1] OR x[n]).

Apply this T times and retain only the first 2H+16 western sites.
This suffices by the light cone. The impulse cannot affect the
payload before the last required live boundary. Eighty-four ticks
after collision, the same 56-bit prefix occurs for either payload.
The two recurring states `0x126f7442f1e713` and `0x2e7e17e2f1e713`
start at relative site −16 and give zero at all three measured sites
thereafter. Information outside this measured region need not vanish.

## Comparing with the source

At every C(k) read both banks of every slot, in order. The first
uses offset 31 in lanes 2–9. The second uses offset 39 in lanes
0–11. Omit a record exactly when all of its bits are zero. At most
one bank per slot is nonempty. A sweep number, surviving-index list
and known source phase play no role in this comparison. The samples
feed no Rule 30 cells.

At even k=2s the retained records are literal eight-bit letters in
the input bank. At odd k=2s+1 the second bank contains each twelve-bit
generated record, including the four spacer zeros. The shared
carrier is the same one-hot data in both cases. When the next
halving removes an odd-indexed record, the next arrival is physically
zero. Every surviving high feeds both the next carrier and the next
output, as the intervention theorem verifies. Whole-epoch
equivalence does not establish an intermediate tape at every
individual source pop.

## Reproduction

From the repository root, with the project Lean and Python environments active,

    lake build Rule30.TrackBrakeCarrier
    python -m unittest tests.python.track.test_track_brake
    python -m research.track.brake.track_brake 1001011000110101 4 --cut 0 7 --backend python

This sixteen-letter example occupies 352,896 sites. It reaches 620
source pops by tick 891. The eleven observed tape lengths are
128, 192, 64, 96, 32, 48, 16, 24, 8, 12 and 8. The last cursor is
four. The optional diagnostic changes one cell after sampling
tick 639. It turns the ordinary transition `101 → 110` into
`101 → 000`. Python runs the finite patch as one orbit and compares
the resulting slots with a separate literal single-bit tag execution.

In the Lean namespace `Rule30.TrackBrake`, the relevant statements are

- `finite`, `layout` and `entry` for the input embedding
- `signal`, `untouched`, `collision`, `cleared` and `exact_lane` for the lane dynamics
- `both`, `shared`, `intervention` and `reuse` for measured bits and causal tests
- `commands` for the corresponding high source commands
- `generations` for the single fixed readout and every generation in range.

The kernel checks the finite transition identities. The row,
all-depth and source results follow by induction.
