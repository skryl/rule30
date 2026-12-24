# A raw halt decision at a physical collision

One moving reader visits a series of adjacent pairs. It takes
**the first pair different from 11**. The near site is one place
east of the far site. In near, far order the outcomes are

| Pair | Action |
| --- | --- |
| 11 | Keep going with the same stride. |
| 01 | Halt here. |
| 10 | Return for another instruction. |

The split occurs when the running front reaches a guard in the
periodic program. A physical count and the next state's stop flag
both affect these cells. The reader can halt on the near bit itself
without an extra read, a final meeting or a trip back to its reference.
On every genuine outgoing scan the earlier pairs are 11 and the first
split has the correct orientation.

There is still **one external straight line**. The reader uses it to
end each nonterminal return, as in
[Spine](TWIN_GATED_BUNDLE_CHAIN_SPINE.md). No internal signal is
known to identify that line or to launch and steer the reader.
Consequently 01 has the stated meaning on these scans. Seeing 01
elsewhere in the diagram does not establish termination. This is
a characterization of the observer and leaves intrinsic Rule 30
universality open.

## The same two sites distinguish different front loads

At any valid launch with argument i, compare the independent
initial row with argument i + d and the same program phase. The
entire western bank agrees. So do all the command samples and all
earlier pairs. At the **same two locations and date** where the
first run splits, the second gives 11. This comparison applies to
terminal as well as nonterminal turns. The larger load is a separate
valid row for the program, with no requirement that it occur in
the original source execution. Neither run receives any edits.

## How the collision works

Alternate [Trigger](TWIN_GATED_BUNDLE_CHAIN_ESCORT_TRIGGER.md)
frames with status frames. Command frame 2 i contains the single
active instruction, with the first pin at physical site 408 at
startup. Status frame 2 n + 1 stores the stop flag for n.

Take the first two presets in a status frame. Observe a guard
after both records have passed. Either arrangement has exactly
one extra selector, so the elapsed time and spatial position agree.

| State of n | Presets | Rear after both records | Front gain | Final credit including the guard |
| --- | --- | --- | --- | --- |
| Live | 1, 0 | 0 | 1 | 2 |
| Terminal | 0, 1 | 1 | 2 | 2 |

The [two outputs](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_COLLISION.md)
of the guard both stay high at the sampled phase while there is
an additional front surplus. When that surplus reaches zero,
the rear selects which output falls. From the status frame's
threshold origin the near cell has (tick, ray) offset (31665, 46413),
and the far cell has (31665, 46414). These constants do not depend
on the table, input, state or running time.

## Why the first split has the right flag

For dimension d set B = 2 d² + 2 and L = B + 2 d. At a launch the
front holds L i. The raw stationary command pulse selects a straight
path for the active line i = r + d q, n = b + a q. The reader
receives the pulse without knowing q or i. At successive candidate
numbers k starting at zero the underlying frame coordinates are

```text
t = r + d k
z = b + a k
R = B z − L t + 1
P = (8229 G − 1) R + L t
```

Relative to the launch, read the pair at tick 15 P + 31665, ray
displacements 181116 G R + 22799 and 181116 G R + 22800.
Physical displacement equals ticks minus rays. Successive differences
are constant, and the first hop from the command pulse and all
subsequent strides fit the light cone.

Every R is odd. Before k = q the surplus is L (i − t), strictly
positive. At k = q it vanishes and 2 i + R is congruent to 2 n + 1
modulo 2 d. Thus the actual first split reads n's status.

## Return only on 10

The return motion is common to every instruction. Return candidate
m starting at one adds 2 d m − 1 frames to the threshold frame,
with a fixed correction for the last guard observation. Its surplus
is L m. In comoving coordinates the reference passes once through
the initial launch and follows the same straight direction forever.
One frame of that line has (tick, ray) displacement
(15 (8229 G − 2), 181116 G).

The unique contact is m = n. The total frame displacement is
L (n − i), and the complete translated row again has the required
argument and command phase. Distance to the reference can be
unbounded, so its use is a substantive remaining observer operation.

The fixed interpreter has d = 4326, L = 37437206 and G =
4974056938045442. Its western period is 7794424976375263140349344
cells. The input varies only a finite region before the zero tail.

## Verification

The Lean namespace `Escort.GuardRun` includes `contact`, `armed`,
`reports`, `before`, `hit`, `decision`, `turns`, `line`, `again`,
`history`, `nearBit`, `routeSpec`, `detector` and `contrast`.
The detector is equivalent to termination of the original two-counter
program under the stated observation rule.

The native check reads two small independently loaded banks with
G = 3 and front sizes 4 and 8. It samples the same two trigger
sites and ten pairs on each. It exercises both orientations of
the physical collision and delayed arrival at identical sites.
The geometry tests separately use synthetic samples for the reader.
Neither finite check runs a full-size interpreter.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunContrast
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_guard_run.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_guard_run
```
