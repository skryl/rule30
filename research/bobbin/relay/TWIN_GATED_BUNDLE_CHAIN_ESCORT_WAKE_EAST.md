# An eastern pattern that excludes every later candidate

The [stationary pair](TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE.md)
distinguishes alternatives by how far west the clock low has moved.
Here the observation is relative to the low itself. Even after
removing its position and date, **each proposed register value has
a finite spatial test that rules out all other values**. Its size
depends on the proposed address. No upper bound on the actual
competing value is needed.

The low still has to come from the [selected route](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md).
Each competing clock turn would also give its own answer. This is
a family of finite tests, and the lengths have no fixed bound over a
run. It leaves both autonomous selection and a uniform halt test open.

## The test

In the translated row put the low at site 408. Let W = 181116 G d,
T = 15 (8229 G − 1) d and S = W − T. One whole epoch moves the low
S sites west in T ticks. The rightmost one advances east exactly one
site per tick, so it moves W relative sites per epoch. Starting from
the loaded period and input i, the exact rightmost site at epoch k is

```text
z(i,k) = 12186 + 2932 max(0, d i − 500) + W k.
```

The input header supplies the initial one. At the first clock low
k = 2 i. After choosing a candidate n, its own clock low is another
3 n epochs later. Use the following tests.

| Question | Proposed rightmost site |
| --- | --- |
| Is the initial register m? | z(m, 2 m) |
| Was m chosen after the preceding rightmost site b? | b + 3 W m |

At proposed site z look for **one high followed by zeros through
a fixed site R(z)**. All inputs and all clock visits use the same
function R. An earlier rightmost one leaves z low. A later one
might seem able to leave a long enough gap to pass the test.
The proof rules this out even for arbitrarily late observations.

## Why a finite number of zeros suffices

[TrackFront.Wake](../../track/front_wake/README.md) pulls a periodic
interval in a Rule 30 output back through the preceding row. The
possible period grows by at most a factor of four per tick. Once a
spatial `010` lies in the interval, it forces the predecessor bits
needed to preserve the period. Here the synchronizing word has to
follow a moving front. The first plate supplies it in every one of
the 15 phases. A copy two stock periods west stays outside the
influence of the arbitrary eastern data for a full epoch.

For comparison starting at a = z + 1 and spatial period one, the
following loose bounds suffice. `East.border` and `East.through`
give their recursive Lean forms.

```text
K = max(0, a + 2 W + 53 − 408)
H = 4^(T K)
J = K + H
B = 408 + (H + 4) T H + W J + 4 (H − 1) / 3
R = max(z, B + 1, 12186 + 2932 d J + W J)
```

In any run at epoch j ≥ J, equality at adjacent sites throughout
[a,B] would give a periodic interval earlier by K epochs, with
period at most H. It extends far enough west to include a
synchronizing word at each of the next T H backward steps. Its
period therefore stays bounded while the interval expands across
the western stock. The propagated equality would make the low
agree with the stock one period to its west, where the bit is high.

For j < J the last term in R already covers the actual rightmost
one, since at every clock turn j ≥ i. Thus no spurious blank gap
can pass. The displayed size is far beyond any feasible replay.

## A moving pair and finite comparisons

`East.once` tests a prescribed epoch k ≥ i against every epoch
of one fixed input. A single pair starts at the prescribed margin
R(z(i,k)) − 408 east of the discharged front, then moves west
at speed S/T, rounded down in total displacement. At every epoch a
finite window of the pair's readings suffices for the spatial test.
The inverse pass uses the next left sample on a stay and the next
right sample on a west step. No predicted values from a simulated
run are supplied. This causal path still needs a preselected margin
and phase, with an external decoder. The size of the detector and
its wait depend on the address being recognized.

`East.first` and `East.fixed` give the spatial tests for the fixed
719-label interpreter. `East.candidate` also covers the rival clock
pulses. The native replay uses a guard of only 256 zeros as a finite
experiment. It compares 16 candidate pairs on the first four epochs
of the smaller program n ↦ 3 n + 1 and checks all fifteen `010`
witnesses. The unbounded result uses the full bound above.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastOnce
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_east.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_east
```
