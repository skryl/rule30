# A selector written by a returning transfer

[Growing transfers](../overview/README.md) move a balance back and forth
and grow it between levels. Here two tests on **one** orbit see the
same level, direction, age, X and Y, but take different branches. The
first test's travelling marker writes the bit used at the second test.
A returning header keeps the two initial amounts separately, even after
all the balance has moved to one side.

The Lean entry point is `Rule30.CompassGrowthChoiceLoop`. The theorem
names below are in `Rule30.Rotor.Front.Pair.Compass.Growth.Choice`.

## Layout and timing

Work in rays, so that a physical site at tick t and ray r is t+r.
One tick sends the bit at r to its XOR with the OR at r+1 and r+2.
Write the same low-first binary pair as in `Growth.input`, with a 1
before each bit of X and a 0 delimiter before Y. Surround the pair with
a 1 on either side. If the pair has length k, this header returns every
p = 2^k ticks on rays 0 and above.

Let D(i) be the distance to the nearest 1 below ray 0 after p·2^i ticks
from this header alone. Find the first i ≥ 4 with D(i) ≥ 2(X+Y)+3.
The search ends by 2(X+Y)+4. Write

* Pⱼ = p·2^(i+j) for the spacing and rⱼ = −D(i+j) for the tap.
* Fⱼ = floor((D(i+j)−1)/2) for the final transfer age.
* S = F₀−(X+Y) for the starting age.
* Nⱼ = Fⱼ−S for the current total and Δⱼ = Fⱼ₊₁−Fⱼ for the growth.

The compiler installs the moving row at reference time 5P₀+S+Y.
The rest is ordinary Rule 30 on blank tails. At successive levels,
observe the following phases at time mPⱼ+s. The first leg at level
zero starts partway through.

| m | Ages s | Direction | Selected tap | End of leg |
|---|---|---|---|---|
| 5 | S…Fⱼ | X to Y | rⱼ | turn |
| 6 | S…Fⱼ | Y to X | rⱼ | repeat |
| 7 | S…Fⱼ | X to Y | rⱼ | turn |
| 8 | S…Fⱼ₊₁ | Y to X, then grow X | rⱼ₊₁ | advance |

The observer in `follow` needs no m. When outbound it uses rⱼ.
When returning it uses rⱼ if the bit at rⱼ₊₁ is 1 and rⱼ₊₁ otherwise.
For a selected tap rᵢ the literal bit two rays above it closes the
leg. If low, continue one tick. If high, wait Pᵢ+S−s ticks, start at
age S and take level i. Read the next direction from the tap one tick
after the test. `loop`, `signal` and `reuse` certify that this procedure
iterates on the compiled seed and that the same tap holds its written
direction at the next observation.

## Why this is a physical choice

At age Fⱼ in phases 6 and 8, X=Nⱼ and Y=0. Both snapshots have the
same pair of marker bits at −2Fⱼ and −2Fⱼ+1. Every ray strictly above
rⱼ₊₁ is identical between the two snapshots. The nearest 1 below the
marker is at rⱼ₊₁ on the first test and at rⱼ₊₃ on the second.
See `paired`, `aligned`, `separated` and `scan`.

At the first test the marker writes 1 to rⱼ on the next tick and 0 to
rⱼ₊₁ after Δⱼ+1 ticks. Erasing both copies of that marker suppresses
both writes (`feed`). Flipping only the completed lower write from 0
to 1 restores the first choice at the second test. It restores every
ray at and above the selector, including the complete header. With
Δⱼ > 0, the ordinary second test advances X by one in one tick.
The edited test instead requests another transfer, with a longer
delay, and toggles the adjacent ray that normally stays unchanged.
See `restored`, `alternate` and `response`. These are intervention
tests. The rest of an edited trajectory need not obey the protocol.

`unbounded` gives such a repeat and an increment at matching
pre-decision balances above any requested bound. The two-pass
schedule here is fixed. The observer still supplies the current
address and age, and computes how long to wait. Independent register
instructions and an autonomous program counter remain open.

## Retention and readout

At every tick the next literal copy of both original inputs lies
within p ticks on the actual orbit (`recurrent`). The same two
amounts remain recoverable indefinitely after the selector diagnostic
(`saved`). These are original inputs, distinct from the changing
live registers.

At a visit with reference time T the support endpoints are −2T and
k+1. A window of radius max(2T,k+1) suffices. The decoder infers T
and k, evolves just the high suffix to its next multiple of p, then
reconstructs the layout, level, phase, age and balances. This costs
a growing aperture. It takes no time label or original inputs
(`prepare`, `extent`, `decoded`).

## Replay

```sh
lake build Rule30.CompassGrowthChoiceLoop
python3 -m unittest discover -s tests -p test_compass_growth_choice.py
python3 -m research compass_growth_choice 1 1 --rounds 2
python3 -m research compass_growth_choice 2 1 --flip 0
```

The first example checks 30 decisions through tick 3839. For (2,1)
the single edit at tick 1029 and physical site 1011 changes the scan
at tick 3074 from ray −21 to ray −18 and the requested delay from 1
to 1021. The replay takes exact finite light cones, checks both
literal header and endpoint decoder, and compares the pass-free
observer with the phase schedule at every decision. Full-row
sampling grows quickly with the header width and level.
