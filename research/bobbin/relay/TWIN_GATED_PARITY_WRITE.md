# Every changed digit can drive a physical write

The [bank](TWIN_GATED_PARITY_BANK.md) makes a two-count debit and
stores the result. A high digit need no longer be read out and
decoded before it can do something. On the same Rule 30 orbit,
**each higher digit directly controls a later hold or toggle**.

[Uniform enable](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWriteGroup.lean) ·
[Unequal results](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWriteAny.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_write.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_write.py)

## A common enable for an entire class of inputs

Let `k = i − [j≠0]` with no underflow. Use the same bank launch,
at any width n holding both input counts. T is the first alert of
the 14-cell [edge reader](TWIN_GATED_PARITY_HEAD.md). Its earlier
local switch has repaired by T+9. Ray q means site `t−908−q` at
tick t. All updates below take place without reader input.

Fix a digit m with `1 ≤ m < n`. Let q be the bank address Jₘ.
Start at T+10 and take the first tick when ray q−1 is low.
This occurs within `2 + floor((q−117)/2)` more ticks. At that tick
the ordinary Rule 30 update reduces to

```
next(q+1) = old(q+1) XOR old(q)
old(q)    = digit m of k XOR polarity
```

Both the delay and polarity are shared by **every** launch with
the same m lower bits of k, across all widths, rear counts and
guard bits. An observer wishing to recover a numbered binary
digit would need the polarity. The cell performing the write
directly uses its physical neighbor. At address 123 this
writes the next bank tap itself, ray 124. The compact replay also
has consecutive addresses 126 and 127.

The [proof of the enable](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWriteEnable.lean)
uses the first-change property of the pulse addresses. Below q
the receiver agrees for all those launches after alignment on T.
Its dynamics cannot be affected by the eastern release during the
required window. If the enabling neighbor remained high, successive
applications of the update would force an expanding set of earlier
sites to have been zero. This contradicts the opposite bits at
rays 116 and 117 at T+10.

## A difference from equal targets

For any two different k values, let m be their least differing
digit. Align the two executions on their respective first alerts.
Absolute dates generally differ. The following holds even if the
guard bits differ.

* If m is positive, a single control at Jₘ makes two equal old
  targets become different one tick later. The target is Jₘ+1
  or Jₘ+2. The other control of the chosen target is low on
  both rows. A witness occurs by four ticks beyond the delay
  bound above.
* For m zero, rays 121 and 122 carry two copies of the same
  logical bit. They control ray 123 at T+16 or T+17. Again, equal
  old targets become different.

Why allow a second target? At the first enable the two old targets
may already differ. In that case they merge. If the nearer pair
fails to split thereafter, its common value must alternate, since
the opposed controls prevent a simultaneous hold. The resulting
lows give the farther target two chances. Either it splits at the
first chance, or it merges, stays equal through the next high, and
splits at the second chance. The [local argument](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWriteLocal.lean)
permits arbitrary remaining inputs consistent with that update.

Every selected write recurs with any prescribed finite comoving
prefix. A common period follows from [dyadic prefix recurrence](../../../Rule30/Cascade.lean).
For a prefix through ray L one sufficient exponent is the larger
launch depth plus 1316+L. This may give an enormous period. There
is no claim of a return to the same absolute site, a fresh first
alert or a new arithmetic instruction at each recurrence.

## Checks and limits

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_write --full
```

The compact bank example uses 64 results and two guards. Its 128
direct forward simulations supply 8,064 unordered comparisons with
unequal results. The replay starts at tick zero, finds the first
packet on each orbit, checks repair, and tests the raw writes.
It also checks all 62 lower-prefix classes of ranks 1 through 5.
For example, results 0 and 4 with guards zero first report at
16,376 and 16,436. Eleven ticks after their respective alerts,
ray 124 supplies 0 and 1. Ray 125 is low on both rows. The old
value on 126 is zero on both and the next values differ.

The finite comparisons check the implementation. Lean proves the
width-independent statements. These results do not route the updated
cells back into a next autonomous debit or single out a halt event.
In particular, choosing a witness by comparing two histories is an
external proof technique. The individual launches never communicate.
