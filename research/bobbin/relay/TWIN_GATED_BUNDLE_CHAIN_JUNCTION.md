# Three physical fields and one meeting per residue step

A fixed reader can follow the 719-label universal interpreter with
**one meeting of moving probes per residue step**. It accepts the
[isolated initial command](TWIN_GATED_BUNDLE_CHAIN_DISPATCH.md)
or a scaled front on the original [balanced periodic table](TWIN_GATED_BUNDLE_CHAIN_BALANCED.md).
Both encodings return to the scaled form.

The meeting is external and uses an unbounded separation. The
reader also steers between visits. These facts still prevent a
conclusion of Rule 30 universality.

## The three cells in the active branch

Let the current argument be `i = d q + r`. The selected line is
`(a,b)` and the successor is `n = a q + b`. A stopped row uses the
identity values `(d,r)` and its own command lane. As in Balanced, the
periodic table uses only `G` and the machine. Set `E = 5G−1` and

```text
B(k,z) = (123360 G k + 15 z, 181116 G k)
```

in (tick, ray) coordinates, with physical site tick + 408 − ray.
Positions below are relative to the current origin.

For a rear dispatch, `A = G+2` and the six command tracks have
exactly one low in total. For every scaled visit, including returns,
`A = E+d`. The first low on `B(k,A k)` selects the command frame.
In both cases that frame is `k = i`. Three physical fields act
relative to `C = B(i,A i)`.

| Field | Sample | What it selects |
| --- | --- | --- |
| Command | A low on a [switch wire](TWIN_GATED_BUNDLE_CHAIN_BALANCED_SWITCH.md) | Stop or a multiplier a |
| Adjustment | A high on the [joint PLUS gate](TWIN_GATED_BUNDLE_CHAIN_JOINT.md) | z = 1 + a r |
| Payment | A low on a guard wire displaced by the selected adjustment | w = 0 for b = 0, otherwise w = 1 + d (b − 1) |

The adjustment test at candidate `h` is a single cell at

```text
C + (31995 G + 14850 h + 15158, 46966 G + 21796 h + 22205).
```

It uses the instant the generated rear reaches zero while the front
marker still matches. The later test uses the selected adjustment as
a physical delay. The result identifies the payment by equality,
without timing a whole output count. In each active frame one
bounded triple passes. The multiplier has six possible command
lanes for the interpreter. There are up to G adjustment choices and
G payment choices, so this saves meetings at the cost of a very
large finite bank. The reader receives neither the residue nor the
current argument as an external input.

## A single return

For each bounded triple the following values are fixed in advance.

```text
u = 0 if w = 0, otherwise w+d−1
D = 2d−1
V = E d + z−1−u
S = E D−a
```

The reference starts at `B(d,V)` and strides by `B(D+1,A+S)`.
The successful branch reaches `C + B(d,V)` after the three tests,
then strides by `B(D,S)`. All connecting hops lie inside the light
cone. `Junction.meeting` proves the two paths meet exactly when both
have taken `i` strides. This is a coincidence test, with no input
counter supplied to either path.

The result has frame coordinate `R = d (1+2i)`, a complete number
of program periods. Its pulse offset `Z` satisfies

```text
Z + d n = A i + E (R−i).
```

The adjustment and payment supply the signed correction because
`d n + z = a i + u + 1`. The meeting therefore leaves precisely
`d n` at the new front. The rear is zero. `Junction.restored`
identifies the entire later row in the translated view. There is no
reload or modification of a cell.

## Scope and checks

`Junction.invariant` and `unique` cover all visit numbers.
`Junction.correct` and `periodic` prove both directions of the
external alarm for the fixed interpreter with either input encoding.
Neither is a local alarm theorem. Later frames still use a first low
and the next origin depends on probe motion.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_junction.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_junction
```

The Python tests include 120 five-step comparisons with independent
slot accounting, local hops at the full interpreter width and two
payments that shift the next origin by 30 ticks. Finite AVX-512
replays check the physical bits of consecutive visits on small
tables. The simulator schedules only the successful pair of a
prelaunched bank. It cannot feasibly instantiate the full-width
reader.
