# Atlas returns a whole finite Rule 110 interval on one row

[See two answers together](https://rule30.computer/#circuits?demo=growth&mode=atlas110&t=26) · [Simulation checklist](https://rule30.computer/#proof?route=simulation)

`ForwardLoom.Atlas.lift` gives every cell of one arbitrary finite interval
of a Rule 110 update **simultaneously** on a Rule 30 row. The output cells
are far apart. For any interval of length n+1 the entire row of answers
returns indefinitely with a common eastward drift. One initial condition
also supports a growing sequence of longer and longer simultaneous
snapshots via `Atlas.simultaneous`.

## Geometry

Take n+3 raw bits. The initial triple occupies sites 6, 3 and 0 of the
seven-site Braid Scan register. Sites 7 through 17 contain the fixed integer
1055, low site first. Commands enter from the west. The finite patch
extends from ray n through site 17, with both exteriors blank. Its
construction reads only those n+3 bits, proved in `Atlas.inputOnly`.

Set k₀=0, k₁=1 and kᵢ₊₁=kᵢ+2^(30+24kᵢ) for i≥1. Set ray i=−24kᵢ−12.
At each of the following ordinary ticks the answer for every i≤n occupies
the single site t+ray i.

    t = 15kₙ + 11 + m · 2^(30+24kₙ)      for any m ≥ 0

The first two answers already appear together at tick 26 on sites 14
and −10. The third checkpoint needs 1+2^54 turns. The enormous bound
comes from applying a general period theorem even when a shorter return
might work.

## Mechanism

The first scan accepts the fourth raw bit immediately. The fixed cap
makes the first emission return fifteen ticks later, simultaneously
with the second emission. Each further scan takes a zero pin, leaving
the last two raw bits in the high and low positions. Two increments and
a high-bit flip restore the pair. Pairs of additional high-bit flips
carry it through the wait. The last flip supplies the next raw bit.
`Atlas.windows` verifies the register at every selected turn.
`Cascade.prefix_period` restores each earlier answer on its own ray.
The instruction choices and waiting lengths are independent of the
input. Only one incoming pin per block supplies the next bit.

A diagnostic change of the actual single cell at its first emission
reverses its answer at every subsequent checkpoint and leaves all older
answers intact, by `Atlas.causal` and `Atlas.older`. At a checkpoint one
can also replace arbitrary data in the interval between the first and
last output rays. The same period preserves every replacement at future
read times, by `Atlas.renew`. These tests are separate from the
uninterrupted orbit.

## Replay

    python -m research forward_loom_atlas 0111
    python -m research forward_loom_atlas 0111 --flip 0
    python -m unittest discover -s tests -p test_forward_loom_atlas.py

The first run reports 10 at tick 26. The second reports 00 after the
diagnostic change at tick 11. Tests cover all sixteen assignments and
exercise the serial waiting mechanism with short substitute gaps.
The simultaneous theorem for long rows uses induction in Lean.
These are physical stored answers with an external reading schedule.
Atlas gives neither a second update using the stored row nor an
intrinsic halt detector. Universality remains open.
