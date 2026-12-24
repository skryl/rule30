# Which moving readers can see a new halt?

A finite-state instrument watching **both light fronts** has a
computable deadline for its first signal on every finite patch
between periodic backgrounds. The deadline can depend on that patch.
This rules out unrestricted halting detection by this arrangement
when the encoding, monitor and observation depths are effective.
It leaves open a reader that can use data arbitrarily far inside the
light cone.

## What the reader sees

Take a western background with spatial period `q` through site
`a` and an eastern background with spatial period `r` beyond
site `b`. Allow arbitrary sites between them. At tick `t`, the
reader sees every site in both regions below, indexed outwards from
their respective endpoints.

| Region | Sites |
| --- | --- |
| Western | `j ≤ a + 5k − t` |
| Eastern | `j ≥ b − d + 1 + t` |

The depths `5k` and `d` are fixed for the run. One can round a
desired western depth up to a multiple of five. Any deterministic
monitor with `n` states can change state and check for acceptance
on every tick. [Monitor.cutoff](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanMonitor.lean)
proves that an acceptance ever occurs exactly when one occurs before

```
n × (8 × 2^(q + r + max(k,d)) + 2k)
```

The mathematical bound permits arbitrary fixed predicates of
the two half-lines. To turn the bound into a decision procedure
the monitor must be computable on the observed inputs. Local tests
of any fixed finite sets of positions meet that requirement.
The monitor has no absolute clock input or ability to modify the orbit.

For the [growing word](PrimeSwitchScanCycle.md), its first few pairs
move east while its newly occupied end moves west. [readEnds](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanEdges.lean)
identifies the first `n` physical pairs and the whole suffix from
index `t−lag` with these observations, for any fixed lag once
`t ≥ lag`. Watching a bounded distance along **each** end is still
subject to the deadline. A stationary site or an intermediate-speed
head can be arbitrarily far from both ends, outside that argument.

## Why five western rays?

Ray `i` is physical site `i−t` at time `t`. Suppose all rays through
`i−1` repeat after `p` ticks from time `s`. The next ray either
settles to that same period within another period or complements
after every `p` ticks. In the latter case the previous ray stays zero.
[Jump.before, latch and echo](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanJump.lean)
give the next three constraints.

| Ray | Consequence of a doubling at i |
| --- | --- |
| `i+1` | Settles to one |
| `i+2` | Becomes the delayed complement of ray i |
| `i+3` | Cannot settle to zero |
| `i+4` | Cannot double again because its predecessor keeps pulsing |

Hence [five and blocks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanSpacing.lean)
extend a common period from `p` to `2p` over five additional rays.
After `5k` rays a common period is `p × 2^k`, valid from time
`s + 5p(2^k−1) + 2k`. The five-ray guarantee is sharp. With
`110010001` at sites 0 through 8 and blanks elsewhere, the half-line
through 2 repeats every tick. The half-line through 7 repeats every
two ticks. Adding ray 8 forces period four even after any transient.
[base, full and six](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanSharp.lean)
prove this example.

A western background of period `q` gives a finite initial clock with
preperiod plus period at most `2^q` by [Exterior.start](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanHorizon.lean).
The [joint clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanFronts.lean)
uses the [eastern prefix bound](../../../Rule30/Cascade.lean) and
shares one power of two across the two fronts. At clock returns,
the monitor must repeat a state within `n` periods. Then its entire
future repeats.

## Replay

The [regressions](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_scan_edges.py)
check all 960 combinations of a length-one through length-four
western period and five free rays. The native runner replays the
sharp example and simultaneous observations on three pairs of
periodic backgrounds.

```sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_scan_edges
lake build Rule30.BobbinLogicTailPrimeEpochSwitchScanEdges
```
