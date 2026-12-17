# Repeating generated probes

Fix one of the four [Twist](../seven_twist/README.md) commands
`g` and one initial bit `b`. One Rule 30 row runs `I, g, I, g, …`
forever. The command cells, state and generated probe can all be
read in the orbit. There is no finite list of stored commands and no
round count in the initial condition.

The probes **move**. These results concern physical cells at stated
times. They give neither an every-tick alarm at a fixed site nor an
autonomous way of supplying diagnostic edits.

## Ordinary evolution

At period `n`, put `t = 560n` and `j = −150n`. Read the following
cells in the original, unshifted orbit.

| Time | Sites | Values |
| --- | --- | --- |
| t | j−8, j−2, j+3 | 0, 1, bₙ |
| t+28 | j−1 | bₙ |
| t+280 | j−83, j−77, j−72 | g(0), g(1), bₙ |
| t+560 | j−147 | g(bₙ) |

`Spring.ordinary` proves all four rows simultaneously for every `n`.
Here `b₀ = b` and `bₙ₊₁ = g(bₙ)`. For the complement command X, the
probes alternate indefinitely (`oscillation`).

## Repeated diagnostic copies

At `t+28`, after reading the probe, optionally flip just that cell.
Write `eₙ` for this external choice. `Spring.observe` proves that the
state at `t+280` is then `bₙ XOR eₙ`. The next state is
`g(bₙ XOR eₙ)`. This holds for **any** sequence of diagnostics, with
the same initial row and unchanged command fields. In particular,
taking X and changing just the probe at period `r` reverses every
later probe, however late `r` is. The theorem `effect` compares two
ordinary Rule 30 runs from the instant of the one-cell change.

## Why no more stock is needed

Each 280-tick slot prepends three 15-bit wall periods and the 30-bit
glyph to a half-phase state, then drives 40 seven-tick pulses. The
safety proof recovers `Motion.legal` from the existing quiet gap.
The [Ripple](../seven_ripple/README.md) lemma at tick 28 supplies
both the probe and the continuation after either direction of edit.
In this frame the gap is measured 75 sites west of the start of
each slot.

The existing [Motion.Loop](../../../Rule30/WatchMotionLoop.lean) construction
closes the two-slot program on its own continuation. A single legal
return gives one ultimately periodic western tail common to both
starting states. The transient length plus period is bounded by
`710 + 2^1120` (`Spring.fixed`). The east starts with a finite seed
and is blank beyond it. The period bound is existential. Computing a
western prefix only needs two 280-bit temporal columns per slot and
the two preceding 75-bit blocks, using left permutivity.

## Reproduction

Run `python -m research compass_bell_aperture_seven_spring 00000000` for eight
ordinary X periods. A one in the argument requests a diagnostic edit
in that period. Use `--gate I`, `--gate 0` or `--gate 1` for the other
commands. The script computes an exact finite light cone of the
requested readings. Its artificial padding outside that cone is
unused. Unit tests check the coupled backward recurrence against
`orbits.rewind`, both starting states, all four commands and
single-change suffixes against direct unshifted sampling.

The kernel proofs are in `Rule30/CompassBellApertureSevenSpring*.lean`.
