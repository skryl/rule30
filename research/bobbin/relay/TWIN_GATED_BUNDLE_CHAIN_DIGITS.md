# Repeated division on one unedited Rule 30 orbit

Choose a positive divisor d. Load i once using the
[periodic divider](TWIN_GATED_BUNDLE_CHAIN_FLOW.md).
After n returns the same register format holds `floor(i/d^n)`.
At each visit a raw low followed by the first high determines its
remainder modulo d. When d ≥ 2 the reader recovers the base-d
digits in order from least to most significant. A zero continues
to give zero. With d = 1 the original number persists.

The register is a unary sequence in the space-time diagram. The
reader finds each new origin from the preceding report. It never
loads a number into the automaton. **Timing remains external.** The [two-probe extension](TWIN_GATED_BUNDLE_CHAIN_PROBES.md) lets a
digit choose the next operation under an external schedule. A local
return flag inside the automaton remains open.

## What is present at a return?

At the initial port (tick 0, site 408) and every returned port (t,x),
read (t+15k,x+15k) for k = 0,1,…. The number of consecutive high cells
before the first low is the current register. This is a diagnostic.
A reader can locate subsequent ports without counting that run.

The [return theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowPort.lean)
proves more than the samples. In coordinates centered on the new port,
the **entire row** has an admissible divider representation. The rear
counter is zero. The west contains the same infinite program. The east
can hold a different history while satisfying the same input condition.
[Translating the view](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFrame.lean)
does not translate or otherwise update the physical row.

## Finding the next port

Let K = 14850+1140d and W = 21796+1687d. From (t,x) scan

```
(t + (K+15)r, x + (K+15−W)r)       starting at r = 0
```

until the first low. From this low's position, scan at relative offsets

```
(780 + Kz, −340 + (K−W)z)           starting at z = 0
```

until the first high. There are at most d follow-up samples. The
current digit is zero for z = 0 and d−z otherwise. Use these two
indices to locate the next origin.

```
s = 2(r+z) + d+1
e = r + 1 + [z > 0]
next tick = t + Ks + 15e
next site = x + (K−W)s + 15e
```

There is no input, quotient or execution bound in this rule.
It uses the unbounded index r. The code uses repeated calls to the
sampler to search for the event, always starting from the same row.

## Why this works

For current input a let q = floor(a/d) and c = ceil(a/d). The
[clock identity](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSync.lean)
is r+z = (d+1)c. The new origin is therefore 2c+1 whole periods
later, with e extra pulses consumed. Each period adds one pulse.
Since e+q = a+2c+1, the remaining register is exactly q. The extra
pulses leave the unread program intact. This remains true when
the register has been entirely consumed.

[Induction over visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRepeat.lean)
proves existence and uniqueness of each location. The
[physical readout](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDigits.lean)
links every report and every unary prefix to ordinary ticks and
sites on the original orbit.

## Independent replay

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDigits
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_digits 2 3 3
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_digits
```

The [replay](bobbin_relay_rail_twin_gated_bundle_chain_digits.py)
obtains the report sequence from raw gates. It then checks every
sample together with the unary reads in a single forward light cone.
AVX-512 gives the following trace for d = 2, i = 3.

| Visit | Tick | Site | Unary value | First low r | First high z |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 408 | 3 | 5 | 1 |
| 1 | 257055 | −120087 | 1 | 2 | 1 |
| 2 | 411285 | −192387 | 0 | 0 | 0 |
| 3 | 462690 | −216492 | 0 | | |

The replay checks a finite example. The Lean proof has no bound
on the number of returns or the initial value.
