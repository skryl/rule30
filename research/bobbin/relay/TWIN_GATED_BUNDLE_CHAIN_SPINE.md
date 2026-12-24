# A single moving reader with one fixed reference line

The same straight line through the origin can mark **all** returns
of the 719-label interpreter. One reader moves through the checks
in chronological order. It compares its position with that line on
the way back. Every stride and branch offset belongs to a fixed finite
set. No moving reference needs to be launched at any step.

The line test remains **external**. Unbounded distance from this line
stores a count. The probe steers using cells of Rule 30, which evolves
without intervention. The theorem does not give a local Rule 30 halt
signal or establish universality of the automaton alone.

## Why every return can use the same line

Write the current argument as `i = d q + r` and the next one as
`n = a q + b`. The [three physical fields](TWIN_GATED_BUNDLE_CHAIN_JUNCTION.md)
give `a`, `z = 1+a r` and `w = 1+d(b−1)` for an active instruction.
The bounded correction `c = w+d−z` therefore satisfies

```text
d n = a i + c.
```

We require `a ≥ d+2` and `c > 0`. This restriction is compatible with
arbitrary two-counter programs. For a table with M labels set
`d = 6 M` and encode state (label, x, y) by

```text
label + M (F · 2^x · 3^y − 12)
```

where F starts at 13 and the table multiplies F by seven on every
active transition. This factor preserves both tests modulo two and
three. The transition changes the two actual counters as before.
For an original line with target label and coefficients `(f,j)` in
the low base-six digit update, install

```text
a = 7 M f
b = target + M (7 j + 14 f − 12).
```

The old `f` is in {2, 3, 6, 12, 18} and `0 ≤ j < f`. Hence
`a ≥ d+2`, `b > a` and `c = d b − a r > 0`.
`Spine.action` and `faithful` prove that the accelerated encoding
preserves the transition and halting. The factor F is a proof
variable. The probe never receives it.

## A serial route

Use width `G = 64 d² + 2`, frame gain `E = 5G−1`, and coordinates
(tick, ray) where the physical site is tick + 408 − ray. Set

```text
B(k,u)  = (123360 G k + 15 u, 181116 G k)
beam(k) = B(k,(E−1)k).
```

The line consists of all spacetime points collinear with beam(1)
and the origin. The command frame is the first low at a relative
offset `B(k,(E+d)k)`. It occurs at `k = i`.

1. Check the stop lane. On a low, report halt.
2. Read multiplier candidates 1 through G−1 in order to the first
   low, adjustment candidates 1 through G to the first high and
   payment candidates 1 through G−1 to the first low.
3. Move to offset `beam(c)` relative to the command frame. Set
   `D = a−d−1`. Both the hop and stride below are fixed branch
   constants.
4. Test the absolute line at arrival, then after each stride
   `B(D,E D−a)` until the first contact. This is the next origin.

The first three steps fit within the light cone, including every
failed candidate. No step uses the argument or checks a visit number.
After t return strides the excess in pulse units above the line is
`(d+1)(i−t)`, so the line is reached exactly at t = i. The total
displacement is `beam(d(n−i))`. The complete translated later row
again has a zero rear and a front equal to d times the new argument.
By `Spine.history` visit j with current argument v has the absolute
position `beam(d(v−initial))` for as long as the machine runs.

## Scope and checks

The universal source uses d = 4314 and G = 1,191,078,146. The western
period has 930,630,357,143,897,904 cells. The east is zero. The
straight reference is fixed for all inputs. `Spine.correct` proves
the external alarm equivalent to termination of the supplied counter
program. The line supplies an unbounded return reference, and that
role has yet to be implemented by the cells themselves.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineHistory
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_spine.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine
```

Small-table tests independently check the physical sample schedule,
the absolute positions of successive visits, and the source arithmetic.
Two finite AVX-512 checks exercise a nonzero return distance and a
transition to a later stop. They use small growing tables. The
full-size interpreter is covered by the Lean argument.
