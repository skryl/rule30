# A moving Queue head starts physical retries

On two families of cyclic tag inputs, a generated tape symbol
starts the [retry circuit](../retry/README.md) on the same
Rule 30 orbit. The first active packet reaches a busy receiver.
The next identical packet produces the first alarm. No observer
selects a time to start listening.

The receiver can wait through an arbitrarily long prepared lead.
The read date and position still depend on the input size.

## What the moving source supplies

Use the [Fuse program](../../../Rule30/CopperFuseCode.lean), with input
`Fuse.input n v true`. At command `K = 92 + 14n` the leading
symbols are `v110`. Command K follows the original input and
reads material written by the cyclic tag system. When v is zero
the program reaches 0110 and eventually empties. When v is one
it continues in a productive cycle without 0110.

For each size, both executions share the same date
`T = 128 × Fuse.epoch n true`. At T the head symbol v is one
physical cell on the moving rank K+1. Its immediate two western
neighbors are 1 and 0 in increasing site order. Those three
sites form the input of a Rule 110 gate. Fourteen ticks later
it outputs v ten sites west of the head. Ten more ticks produce
three copies of v.

[RetryDock](../../../Rule30/MovingReelRetryDock.lean) computes the initial
row by a right-bounded inverse. There are no writes during execution.
[RetryRay](../../../Rule30/MovingReelRetryRay.lean) proves the rank by an
ordinary rightmost difference. Each resulting row is blank
sufficiently far east and periodic sufficiently far west. The
period bound can depend on the preparation.

## Physical tape verification

[RetryHeader](../../../Rule30/MovingReelRetryHeader.lean) places the common
18-cell program above the rank. The existing Queue clock interface
requires comparison ranks of every order. For that interface alone
we extend the measuring field into the negative half-line. This
auxiliary row is never installed in the automaton.

[RetryMeasure](../../../Rule30/MovingReelRetryMeasure.lean) and
[RetryBand](../../../Rule30/MovingReelRetryBand.lean) prove that every rank
needed through command K is a real change on the actual initial row.
All comparisons, including their references, use only nonnegative
moving indices, where the physical and auxiliary rows always agree.
[RetryRead](../../../Rule30/MovingReelRetryRead.lean) proves that the moving
row parses to exactly the intended command and full tape at every
step through K among commands and lengths inside the supported
bounds. In particular, the generated symbol at the certified head
is the same cell the retry circuit consumes.

## Travel and alarm

For any even m with `6m ≥ 17(T+24)+600`, the transport itself
accepts a source at site `23+6m`. The complete tape proof uses a
larger m to leave room for the reference bands. At each hop the
three copies toggle and travel six sites west in ten ticks.
They reach sites 8…10 at `U = T+24+10m`.

| Tick with k ≥ 0 | What happens on the active branch |
|---|---|
| U + 13 + 13,367k | Packet 1100 reaches sites 3…6. Site 2 alternates busy and ready. |
| U + 17 + 13,367k | The receiver has consumed the packet and its status. |
| U + 1,120 + 26,734k | The busy receipt gives no alarm. |
| U + 14,487 + 26,734k | The ready receipt triggers the fixed alarm. |

[RetryLine](../../../Rule30/MovingReelRetryLine.lean) proves the transfer
along a fourteen-cell periodic strip. [RetryPast](../../../Rule30/MovingReelRetryPast.lean)
uses synchronizing marks to recover the strip through the inverse
preparation. The sensor values at offsets 0 and 14 coincide during
the long approach. They disagree in the alarm word.
[RetryTravel](../../../Rule30/MovingReelRetryTravel.lean) combines this
exclusion with the fixed receiver proof for every remaining start.

[RetryBridge](../../../Rule30/MovingReelRetryBridge.lean) gives the exact
all-time result. The fixed 4,580-site word and the 4,096-tick test
of site −948 both succeed exactly on the final line of the table,
only when v is zero. Eventual detection is equivalent to both
cyclic tag exhaustion and occurrence of the tag pattern on these
two families.

## Cost and verification

The capacity proof is expensive. At n = 0 it reserves 1,827
comparison levels and a transport length above 2^1835 cells.
The calendar and size formulas are effective. The checks below
replay the tag program separately and use smaller dyadic ranks
with shortened waits for the physical runs.

```sh
lake build Rule30.MovingReelRetryBridge
make orbit_fast preload_fast
python3 -m research moving_reel_bridge
python3 -m unittest discover -s tests -p 'test_moving_reel_bridge.py'
```

The [native replay](moving_reel_bridge.py) checks the moving change,
each transfer, all sampled packets and the full sensor trace. At
rank 1 with T = 128 and m = 708 the first report was at 21,719.
The companion input stayed quiet throughout the replay. The
unbounded claims above come from Lean.

For general universality we still need to remove the scheduled
contact, prove access to later commands without a reserved rank
limit, and exhibit common periodic exteriors for the whole family.
The retries repeat a stored decision from a single generated head.
