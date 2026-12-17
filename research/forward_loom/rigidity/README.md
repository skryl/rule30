# Two exact carrier rays rule out higher Queue taps

Can an earlier literal Queue tap sit at the upper end of a fast
westward return carrier? Three natural periodic carriers give a
precise obstruction. This includes the period-18 Lane used by
Queue Sentry. A finite disturbance or a different carrier may still
work.

Use moving coordinates F(t,j) = x(t,j+t) on an ordinary Rule 30
orbit. Take **two adjacent rays** j and j+1. Suppose they follow
their carrier values from some time onward, at any spatial offset
and any temporal phase. Then

* No rightmost difference of the initial row from any of its
  moving time translates can lie at j or above.
* In a Fast Clock, every tap lies strictly below j. Every initial
  cell from j eastwards and its entire moving history are forced
  to equal that same carrier.
* No assumption on the remaining eastern suffix is needed.

The proof is in `Rule30.ForwardLoom.Rigidity`. Import
`Rule30.ForwardLoomRigidityEast`. See `Family.limit`,
`Carrier.noTap`, and `Carrier.fixed`.

## Finite intervals

These carriers each have a diagonal of zeros running west at
unit speed, suitable for transferring a difference from the
neighbor just east of it. The Lean definitions give their full
periodic rows. The three identifiers below use `carrier.ring`.

| Ring | Moving period | Spatial period | Ticks forcing the next ray at t |
| --- | ---: | ---: | --- |
| (3,3) | 18 | 36 | t−6 through t+8 or t−10 through t+31 |
| (5,5) | 20 | 8 | t−4 through t+6 or t−1 through t+2 |
| (4,3) | 28 | 28 | t−2 through t+2 |

The two windows in each of the first two rows correspond to even
and odd starting positions. The spatial origin is one cell east of
the ring's designated zero. All offsets and times are ordinary
integer coordinates. These are sufficient windows.

If the two rays match on the inclusive interval [A,B], the pair
m sites east must match on [A+10m,B−31m]. If the k-th Fast Clock
tap is at j+m, with clock period P, then necessarily

    B < A + P·2^k + 13 + 41m.

A rightmost difference persists on its moving ray. A shift of a
carrier trace always overlaps the original value somewhere within
fourteen consecutive ticks. This proves the bound. See
`Carrier.wedge` and `Carrier.finite`. A long interval that only
satisfies the westward zero diagonal need not have two such exact
carrier rays.

## How the finite check works

An unknown prefix of m upper cells determines m−2 cells a tick
later. Given the later prefix, each choice for the two earlier
high bits recovers one earlier word. The search extends potential
prefixes one cell at a time, then removes those without any possible
past or future neighbor. It only needs widths up to 22 here.

The Lean kernel checks 1,584 local exclusions. A direct exclusion
violates the prescribed pair's update. The other steps exclude both
extensions or all four possible neighbors using earlier exclusions.
Each step includes its required earlier and later time margins.
The argument is independent of the search and does not assume the
unknown rays themselves are periodic.

    python -m research forward_loom_rigidity
    python -m research forward_loom_rigidity --lean | diff - Rule30/ForwardLoomRigidityTable.lean
    python -m unittest discover -s tests -p test_forward_loom_rigidity.py
    lake build Rule30.ForwardLoomRigidityEast
