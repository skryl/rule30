# A generated branch before an arbitrary compiled continuation

[Portal](../../../Rule30/QueueDialPortalResult.lean) takes any finite two-counter
program, initial configuration and even number of independent labels.
A single ordinary Rule 30 orbit carries the eight-rule Track execution
and a stationary receiver. Watch site zero on every tick from startup
for the vertical word `010`.

| Number of high labels | Actual Track branch | Receiver |
|---|---|---|
| Odd | Discard the continuation and drain | First report |
| Even | Resume the original program and counters | Silent forever |

**This is a one-sided detector.** Every report implies exhaustion.
If the resumed program halts later, that halt is missed. The result
is exact whenever the resumed program runs forever. The branch has
a known rank and the placement still carries parity information.

## Preparing the branch

Use the [B67 continuation](../../forward_loom/b67_parity/README.md). Its short tape
v restores the original compiled two-counter tape upon expansion by
the payload P. Every compiled P has length 2m and a high at its
midpoint. Given N labels, choose any h with `2^h ≥ 2mN + 3m` and
write `D = 2^(h+2)`.

Place the labels before the continuation region and their complements
after it. Both copies encode zero by 2m zeros and one by a singleton
one. Since N is even, the two copies have equal parity. Together
they have length `(2m+1)N` and exactly N highs. This
[balance](../../../Rule30/QueueDialPortalBalance.lean) fixes the source
length and the [cost](../../../Rule30/QueueDialPortalCost.lean) of the first
two sweeps at each label width.

The [sweeps](../../../Rule30/QueueDialPortalFlow.lean) generate G. For
every slot i, [selection](../../../Rule30/QueueDialPortalFork.lean) proves

```
G[D i + D/2] = v[i] AND (the number of high labels is even)
```

Choose the first high in v, which
[always exists](../../../Rule30/QueueDialPortalCompiled.lean). X encodes
zero as `10000000` and one as `01000000`. The first raw bit of
the [generated record](../../../Rule30/QueueDialPortalBranch.lean) is
therefore high exactly on the drain branch. Its rank k is the cost
of two sweeps plus `8(D i + D/2)`.

## Sampling a live command

Let L be the initial X tape length and R the flattened table length.
Set `U = 2^(L + 8 + k(R−1)) + N`. At each rank r add `2^r · 4Ur`
to the usual binary launch age. The [physical path](../../../Rule30/QueueDialPortalRun.lean)
has unique positive waits and uses the original parsing band.
For initial age E and s high labels, the trial tick T is the
table period times

```
2^k · (4Uk + 4U + 8) − E + 2^(k+1) · s
```

The placement adds one stride per high and requires no forward
tag execution. The [scale bound](../../../Rule30/QueueDialPortalDial.lean)
makes T strictly inside the command on both branches. The
[contact](../../../Rule30/QueueDialPortalTime.lean) is a whole-period echo
of the raw head voltage. A high at `19 + 104T` gives the first
report at `209T + 43`. A low shields the station forever.
[Report](../../../Rule30/QueueDialPortalReport.lean) also verifies separate
one-cell diagnostic reversals. Ordinary execution needs no edits.

[Resume](../../../Rule30/QueueDialPortalResume.lean) proves that the exact
compiled continuation returns on this same row on the silent branch.
Every future live command has a unique moving route. Verifying that
route still uses the tape and clock information.

## Checks

```sh
lake build Rule30.QueueDialPortalResult
python3 -m research queue_dial_portal
python3 -m unittest discover -s tests -p test_queue_dial_portal.py
```

Python replays short payloads, including the B67 toy continuation.
At N = 2 its four trials have rank 55,128. The timing check uses
full integers. The native Rule 30 replay uses a reduced receiver
distance. Lean covers the general continuation and full installation.
