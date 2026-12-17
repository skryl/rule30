# One fixed-speed receiver for a pair of generated heads

[Sync](../sync/README.md) used a different stride for each input.
[Stamp](../stamp/README.md) explains the obstruction. A canonical probe date
and its stride reveal the entire initial word, even at later full-period
retries in this family. Here both alternatives use exactly the same
96-bit program rail and the same stride `2^96` for every input size.
The receiver waits for a later sample on the **same moving ray**.

## Exact scope

Fix the eight-rule Track payload `00100`. For every height `h ≥ 0`
let `N = 5·2^h`. Choose all the surrounding letters of an N-letter input,
requiring positions 0 and `4·2^h` to be zero. Leave position `2·2^h`
free. Also choose any extra number of full periods and any station
distance parameter. These choices fix one rank, contact site and
capture time. Only now choose the free bit `b`.

Both raw queues run on ordinary Rule 30 with fixed periodic tails. At
command `k = 40N − 20`, phase four, both queues have consumed all
initial letters. Both carry generated data. Their heads are `!b`.
The physical tap at rank `r = 3k+1` reads `b` strictly inside that
command, at a time that can differ between inputs. A single later time
`T` and site `J` work for either input. At `T` the contact reads `b`
and the whole half-line to its west agrees across the two inputs.

* With `b=0` the source first empties at `40N`. The receiver at site
  73 sees five consecutive zeros, regenerates the westbound pair,
  and the site-zero alarm fires.
* With `b=1` the source never empties. The station stays on its prescribed
  clock for all time, with no five-zero event.

[Batch.shared](../../../Rule30/TrackReturnResult.lean) combines the claims.
[Batch.moves and Batch.borders](../../../Rule30/TrackReturnBoard.lean) certify
the raw commands and common exterior. [Batch.alarm](../../../Rule30/TrackReturnGate.lean)
connects the stationary detector to the source stopping predicate.

## Calibration

In units of `2^96` ticks let `E0,E1` be the two standard initial queue
ages. Substituting X1 for X0 adds
`D = E1−E0 = 7·2^a` where `a = 24·(2·2^h)+1`. The origin waveform at
rank r flips after `2^r` strobes. Start at age 1, adding that half-turn
if needed to make the value zero. Walk in increments D. After
`2^(r−a)` increments the value must be one, by seven half-turns.
[Bisection](../../../Rule30/TrackReturnSearch.lean) keeps a zero and a one at
the ends of a shrinking bracket. The waveform can oscillate arbitrarily
inside the bracket. After `r−a` choices one obtains adjacent samples
at ages `S,S+D` reading zero and one. This search uses only the
height and the origin clock.

For any `m ≥ 0` the [shared elapsed time](../../../Rule30/TrackReturnTime.lean)
in strobes is

```
W = S + (2^157 + m)·2^(r+1) − E0
T = W·2^96
```

The large constant clears both canonical probe times. The full-period
term preserves the two endpoint readings. W is even. Both canonical
probe dates are odd, as are all their full-period retries. The shared
date is deliberately off that schedule.

## What a change to the moving bit does

[Batch.transferAt](../../../Rule30/TrackReturnTransfer.lean) fixes only the cells
strictly east of the earlier probe. Supply any value at that probe and
make arbitrary changes farther west. Rule 30 takes the supplied bit
to the later contact exactly. The proof uses the rightmost difference
property. Separately, changing only the **later** contact reverses the
site-zero decision. These two intervention claims cannot simply be
composed. An earlier edit can also spoil the western receiver.

The receiver schedule is shared by the two choices. The finite western
adapter at initialization is computed from the selected raw row and
may depend on the bit. The schedule depends on the surrounding letters
through E0. The construction handles a restricted source with a known
decision command. It gives no unknown-time admission or universality
proof. Even one waveform evaluation at full size can be extremely costly.

## Replay

```sh
make orbit_fast
python -m research track_return --diagnostics
python -m unittest discover -s tests -p 'test_track_return.py'
lake build Rule30.TrackReturnResult
```

The large instances check raw source steps and exact time bounds only.
A separate small example uses source rules `1,0` and a rank-seven
period-one rail, without the full program header. Both input bits have
already been consumed at command 2. The runner evolves the installed
Rule 30 rows through tick 396863 and checks site 73 every tick.

| Input | Generated queue | Earlier probe | Shared capture | First five zeros |
|---|---|---:|---:|---:|
| 01 | 0 | 331 | 2658 | absent through 396863 |
| 11 | 10 | 2505 | 2658 | 396611 |

Both contacts occur at site 115243. A contact flip swaps the two
outcomes over this interval. A probe flip reverses the contact but
produces five zeros at 386884 and 396013 respectively. The second
case shows exactly why a separate proof would be required to make
an isolated early intervention control the final detector.
