# One bit at both ends of a Drum wire

An ordinary Rule 30 orbit carries a bit from a generated output
to **every later input pin** at the exact spacing used by
[Drum](../../penta/drum/README.md). The initial rows differ at one cell.
The input value, output value and its complement are all literal
cells. A separate intervention test reverses the later inputs by
flipping just the output cell once.

**This is a separate medium.** It stores one bit in total. It gives
a causal connection at Drum's coordinates, without executing Drum's
five-phase operations or retaining independent pending packets.

## Sites and timing

Let X = −18k and T = 39k for any block k. Choose b = 0 or 1 at
site −1 of the initial row. Sites 0 through 3 are `1101` and the
remaining east is blank.

| Tick | Site | Value |
| --- | --- | --- |
| T | X−1 | b |
| T+7 | X | NOT b |
| T+8 | X−1 | b |
| T+39 | X−19 | b at the next block |

At the start of each block the five cells X−1 through X+3 form
`0x16+b`, low bit west. Sites X−19 through X−2 hold `0x3178e`.
The trace at X−20 is `0x29ff6e8dfd`, earliest tick in the low bit.
Where the trace is low, X−19 agrees with `0x400807000`.

The [western field](../../../Rule30/MovingReelThread.lean) is fixed by the
translated return. The [finite check](../../../Rule30/MovingReelThreadGate.lean)
permits both values of the unknown eastern neighbor on every tick.
The [block proof](../../../Rule30/MovingReelThreadStep.lean) preserves the
whole following field for either bit. [Induction](../../../Rule30/MovingReelThreadLine.lean)
gives all blocks and a common eventually periodic western exterior.
No operational observation is needed to keep the value moving.

## Affine addresses and causal check

For payload length m let W = 254+41m blocks per visit. Let S be
the initial slot count, j the emitting visit and i the child.
With block offsets k and r in their respective visits, take

```text
u = W j + k
v = W (S + (3+m) j + i) + r
```

The [connection theorem](../../../Rule30/MovingReelThreadAffine.lean)
proves that the early input of v equals the late output of u.
For fixed S ≥ 1 and m the delay 39(v−u)−8 grows without bound
with j. The very same orbit works simultaneously for all these
addresses because it keeps relaying the same value.

The intervention theorem compares the ordinary orbit with a copy
changed at site −18u−1. Invert the cell either at tick 39u or at
tick 39u+8 and then evolve normally. In either copy the early
pin at v holds NOT b, for **every** v > u. This establishes causal
influence even for arbitrarily long delays. Diagnostic changes are
absent from the ordinary orbit.

To connect Drum, independently generated child bits would need to
remain distinct while their waiting intervals overlap. Another
requirement is to admit each result into the active register on
the correct visit. A passive one-bit return does neither.

## Replay

```sh
python3 -m research moving_reel_thread 1 8 --trace
python3 -m research moving_reel_thread 1 8 --edit 2 8
python3 -m unittest discover -s tests -p test_moving_reel_thread.py
lake build Rule30.MovingReelThreadAffine
```

The [replay](moving_reel_thread.py) constructs the required causal
cone of the infinite field. The [tests](../../../tests/python/moving_reel/test_moving_reel_thread.py)
compare scalar and native evolution, check both perturbation times,
and route an example from block 49 to block 254. Repeated edits
are a diagnostic only.
