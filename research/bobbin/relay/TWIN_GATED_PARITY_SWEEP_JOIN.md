# Two independent paths meet again exactly on a changed zero

The two readers start together at −951 on tick zero, separate, and
never read one another. **They meet at a positive tick if and only
if the computed front count is zero.** On a hit they eventually
stay together forever. On a miss their order is strict at every
positive tick. A translated input tests equality to any specified
constant.

[Zero and equality](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepJoinMachine.lean) ·
[Primary](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepJoin.lean) ·
[Guide](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepJoinPilot.lean) ·
[Contact proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepJoinContact.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_sweep_join.py)

## What decides the meeting

Let p be 1 for nonzero rear j and 0 otherwise. As in the
[marked sweep](TWIN_GATED_PARITY_SWEEP_MARK.md), assume `i ≥ p`.
The bank takes 2i and j and produces `2k+p`, where `k=i−p`.
For n-bit i and j use bank capacity n+2 and a single initial
bit change at ray `F=Jₙ₊₁`. Ray q is site `t−908−q` at tick t.
The [tap addresses](TWIN_GATED_PARITY_BANK.md) depend only on width.

* The guide scans the launch at five rays per tick. On finding the
  changed bit it moves to the marked ray itself. Thereafter it moves
  one site east per tick without reading further cells.
* The primary waits for the [first local packet](TWIN_GATED_PARITY_HEAD.md),
  reporting p and the guard bit. The [post-repair walk](TWIN_GATED_PARITY_SWEEP.md)
  then finds the first ray where the actual receiver differs from
  its low-bit reference. The primary follows that ray east forever.
  The adjacent local enable and XOR update still occur.

Both movements have speed at most four and are driven by finite
states and bounded raw windows. The proof gives two separate step
functions. Neither has a contact input. Their next states are
unchanged even on coincidence.

The extra capacity is important. If k is zero, the pulse count
agrees with p through the extra digit. The unmarked receiver
therefore agrees with the reference through F. The single initial
bit change persists at F and makes F the **first** differing ray.
If k is positive the natural first difference is at Jₘ₊₁ for the
least set bit m of k, strictly before F. The mark cannot affect
that earlier ray. [Release](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepJoinSplit.lean)
proves both cases. The spare digit prevents cancellation at F.

While the primary tracks the first packet, the guide has already
departed west. Its final marked ray lies strictly beyond that edge
and the initial 21-step transfer. A scan step checks all five new
rays before passing them, so it cannot overshoot and spuriously
meet. After its decision the primary follows the selected ray.
This excludes false positives for the entire infinite future.

To test `k=u` for an n-bit query u, translate i by `2^(n+1)−u`
before doubling, allowing one further capacity bit. The low n
result bits vanish exactly on equality and the next bit vanishes
as well on a hit. No payment or zero test is performed by the
loader.

## Direct forward checks

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_sweep_join --full
```

The compact examples use even j and `i=2^(n−1)−j/2` with either
guard. The two stage multiplicities are (2,2), (1,1) and (10,2)
at widths 3, 4 and 6. They give the required pulse alignment. The
test records ordinary forward rows. The two transition functions
run independently and a separate comparison checks every tick
of the recording.

| Width | Rear | First packet | First mismatch | First later meeting | Final gap |
|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 20,816 | 20,837 | none | 1 |
| 3 | 6 | 20,711 | 20,732 | 20,733 | 0 |
| 4 | 0 | 15,656 | 15,677 | none | 5 |
| 4 | 14 | 15,431 | 15,453 | 15,454 | 0 |

The table shows guard zero. Finite simulation checks the trajectories.
The no-later-meeting claim on every miss is an infinite Lean result.

Both paths belong to passive observers.
Their separation can be unbounded. The Rule 30 row cannot sense
an observer coincidence, and there is no automatic branch into
another machine instruction. The computation tested here is a
single count operation.
