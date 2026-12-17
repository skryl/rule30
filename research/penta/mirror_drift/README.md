# One-cell transmission on the Penta mirror

A single periodic Rule 30 row carries all outgoing reports in
[Roll](../mirror_roll/README.md). Each high changes one cell before one step.
The cell then travels as a recoverable difference at speed one. At a fixed
panel the transmitted value is one raw cell with a fixed polarity.

The full system now has three rows. The marker evolves independently under
Rule 30. The outgoing row takes a locally gated OR from the computing row.
The computing row can take a returning OR. The westbound shift and local
wiring still provide assistance. The stationary alarm is exact in this
hybrid system. Universality of unmodified Rule 30 remains open.

## Local gate

The outgoing seed has spatial period 2364258. At each tick test the
27-bit words starting at sites −1 and 0, packed low site first. Where
the value is 108780566, OR the current bit at site −1 of the computing
row into the starting cell of the word. Then apply ordinary Rule 30
everywhere on the outgoing row.

There is no clock input or stored copy. For **every** raw input history,
including arbitrary noise between reports, the only openings are

    t = 69537 k + 8
    x = −(k mod 2).

The opening cell is low. Every admitted high therefore changes exactly
one raw cell and a low changes none. Every tick without an opening is an
ordinary Rule 30 update. The [gate](../../../Rule30/PentaMirrorDriftPort.lean),
[write](../../../Rule30/PentaMirrorDriftSend.lean) and
[rail](../../../Rule30/PentaMirrorDriftRail.lean) theorems prove these claims.

## Why the gate renews

In the eastbound frame use ray number `u = t − x`. Interval `k` starts at
ray `69537 k + 8 + (k mod 2)`, for every integer k. Even intervals have
69538 rays and odd intervals 69536. The initial row is obtained at t = 0,
with all landing bits low. The layout in order of increasing u is

| Section | Even | Odd |
| --- | ---: | ---: |
| 26-cell tiles, including one landing tile first | 2660 | 2656 |
| 102-cell blocks | 3 | 4 |
| 46-cell connector | 1 | 1 |
| 26-cell high cap | 1 | 1 |

Within each section the packed words use increasing physical site order.
The starting phase is `(t + 1 − (69537 k + 8)) mod 17`. The connector
shifts the phase by 10, giving exactly the next interval's phase at the cap.
The [word tables](../../../Rule30/PentaMirrorDriftBrick.lean) are checked directly
against Rule 30. The [spatial proof](../../../Rule30/PentaMirrorDriftField.lean)
allows either value for every landing tile, independently.

The gate word appears at phase one on the rightmost cell of an unwritten
landing tile or 26 rays later after a high. The latter occurrence cannot
reach either actuator at phase one. At phase one the low and high tiles
are 20835851 and 54390283. Their XOR is exactly `2^25`. The single OR
therefore changes just the landing label and retains every earlier one.

## Delivery and alarm

For any two input histories, at every tick after emission, the raw cells
on the report ray differ iff the corresponding input bits differed.
This is [`Drift.dependence`](../../../Rule30/PentaMirrorDriftRail.lean). Later
admissions can differ arbitrarily.

At Roll panel `i = place D N k`, the ordinary data cell at site i
has the right value up to the high bit of the low tile at phase
`(i + 1 + k mod 2) mod 17`. This polarity is static. At the sole
marker contact the panel XORs that bit with the data cell and sends
the result west on the existing auxiliary return. This works for
every positive N and even D at least two.

[`Drift.exact`](../../../Rule30/PentaMirrorDriftEcho.lean) proves the resulting
all-time return law with any preload.
[`Drift.reportGate`, `written`, `panelRead` and `alarm`](../../../Rule30/PentaMirrorDriftBoard.lean)
apply it to the fixed universal sender. The stationary plate fires at
some tick iff the input machine terminates, equivalently iff it fires
arbitrarily late.

## Replay

Run `python -m research penta_mirror_drift --raw`. The small line with D = 2 and
N = 1 sends 11001 on a trace with distracting interstitial bits. It uses
the chunk representation at both gates every tick. The direct light cone
independently yields openings at ticks 8 and 69545 on sites 0 and −1,
and the first high arrives at site 69533 on tick 69541. The raw replay
uses the synthetic transmitter input. The universal sender connection is
checked in Lean.
