# Two literal bits control recurring gates at arbitrary depth

Choose any minimum depth. A finite initial patch on zeros puts two
independent bits **u** and **z** next to a target farther out.
The same three moving cells perform the following writes forever.

| u | z | Odd pulse flips target | Even pulse flips target | Marker at second pin ever reports |
| --- | --- | --- | --- | --- |
| 0 | 0 | Yes | No | No |
| 0 | 1 | Yes | Yes | Yes |
| 1 | 0 | Yes | Yes | Yes |
| 1 | 1 | No | Yes | No |

The two controls are NAND and OR. An external record token can
report their conjunction, XOR of the inputs, at a particular
marker. This last test refers to a **specified** position in the
moving frame. Other positions may report as well.

[Theorem](../../../Rule30/CouplerStripeRiseRelayResult.lean) ·
[Layout](../../../Rule30/CouplerStripeRiseRelayInput.lean) ·
[Native replay](coupler_stripe_rise_relay.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_relay.py)

## Preparing the row

Use coordinates relative to the ray moving one cell right per
tick. The seed is `0xde2d3d3b`, low bit first, at 0 through 31.
Write P = 131,072 × 2ᵐ for a positive rank m. Let i be the nearest
high strictly west of zero at time P on the seed. Require that
the marker at 2P lies strictly west of i − 1. [One of any two
successive ranks works](../../../Rule30/CouplerStripeRiseRelaySetup.lean).

Use phase e = 0 if i − 1 is high at P, otherwise 1. In the latter
case site i forces i − 1 high on the next tick. Take the seed
after e ticks in the moving frame and set three cells.

```text
west                                             east
… 0 0   y      z      u     [unchanged eastern part] …
       i−2    i−1     i
```

Choose y freely. Cells farther west can also carry arbitrary
finite data without disturbing the gates. From this point on
only Rule 30 acts.

## What happens on the orbit

Read the pulses at ticks qP − e for q = 1, 2, 3, … . At those
times all the cells from i + 1 to −1 are low. Site i holds
u XOR (q mod 2). Whenever this bit is low, site i − 1 holds
z XOR u. Thus the first high west of zero occurs at i, at
i − 1, or strictly deeper. These are [actual far scans](../../../Rule30/CouplerStripeRiseRelayChoice.lean)
with data transfers on the same orbit.

In the moving frame the next target equals the present target
XOR the OR of its two eastern neighbors. Substituting the bits
above gives the [two gate controls](../../../Rule30/CouplerStripeRiseRelayGates.lean).
The target may also change between pulses. Toggling y in the
initial patch complements the target at **every** tick. Both
inputs and all cells to their east return after 2P ticks. The
[whole strip through the target](../../../Rule30/CouplerStripeRiseRelayCycle.lean)
returns after 4P ticks.

For the report, wait 131,072 − e ticks and start the
[record detector](BANK_VOTE_STOP.md). When u = z, the prefix
through i − 1 matches a phase of the seed whose marker skips
that position at every positive clock. Otherwise the first
mismatch at i − 1 stops all deeper advances there. A later
visit produces an [exact tie at this position](../../../Rule30/CouplerStripeRiseRelayMarker.lean).
No simulation deadline enters this equivalence.

This combines nonlinear writes with address selection. The two
operands return unchanged and the target lies west of both.
A result on that target cannot propagate back east in this
frame. A general computation still needs to pass results into
subsequent operations on a growing store.

## Replay

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_relay
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_relay
```

At each sampled rank the replay checks all eight inputs,
eight pulses, two full returns and all intervening record
contacts. It uses a finite strip of the physical orbit. Lean
proves the unbounded statements.
