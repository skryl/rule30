# The last chance to change the alarm

The [newborn-cell experiment](../pin/README.md) has a sharp timing
boundary. On input 11 a single raw change can reverse the stationary
01 alarm at tick 131,328. In the very next tick the same moving bit
is already beyond the detector's reach. It still changes the raw
phase-three head observed much later.

## A one-tick comparison

Start with the queue `110` and the unchanged five appendants. On each
separate diagnostic run, change one cell at tick `t` and site
`t + 10583604`. This follows the rank-four cell as it moves one
position east per tick. The normal run has no changes.

| Diagnostic tick | Receiver input at 131,330 | Raw head at 4,722,432 | First stationary 01 |
| --- | ---: | ---: | --- |
| Unchanged | 1 | 0 | never |
| 131,328 | 0 | 1 | 33,844,133 |
| 131,329 | 1 | 1 | never |
| 131,330 | 1 | 1 | never |
| 4,722,432 | 1 | 1 | never |

[The main result](../../../Rule30/BobbinReachResult.lean) covers every
tick from the first listed edit to the last, inclusive. In every case
the later head flips on the original observation schedule, and no
parse at that scheduled date can have a high head. Only the first
edit makes the alarm fire. [The last-tick theorem](../../../Rule30/BobbinReachCut.lean)
also covers every later edit on that ray, with no upper time bound.
The experiment makes no claim that the altered rows parse as an
alternative source computation.

There is a stronger statement about the growing arm. **Every pending
source bit at every launch from command two onward** has a raw tap whose
alteration flips its later scheduled head but leaves the physical
detector silent. This sharpens the earlier geometric estimate that left
the last eleven positions unresolved. The detected event branches at
birth. The accumulating data do not feed this detector.

## Why the moving band leaves the receiver

The [general bound](../../../Rule30/BobbinReachEdge.lean) applies to
any binary queue running on a dyadic clock with a permanently locked
station of the specified kind. Let the clock period be `P = 2^m`, the
initial age `E`, and the tick when the station locks `S`. The station
has coordinate `d`. In the locked state a periodic wall and eleven
cells to its east suffice to keep every downstream 01 detector silent.
One may even keep rewriting cells strictly east of those eleven at each
tick.

The key [position estimate](../../../Rule30/BobbinReachGeometry.lean)
uses the western wall itself. It cycles through thirteen phases. Within
thirteen ticks it has phase zero. Comparing that wall in the moving frame
after any dyadic interval `D` exposes a mismatch within six cells of
`d − D`. The rightmost discrepancy for `D = P·2^r` is exactly tap
`r`. Its physical coordinate at time `t` is therefore at least
`d − P·2^r − 19 + t − S`.

When `t > S + P·2^r + 30`, the entire interval from that tap eastward
lies beyond the eleven protected cells. For a queue of length `L` at
command `i`, the pending ranks are `i+1` through `i+L`.
The launch age is at least `2^(i+1+L) + 3·2^i`. Thus

```text
P·E + S + 30 < 3·P·2^i
```

suffices for the entire payload and even the next rank. The bound does
not depend on queue contents or length. In the [specific run](../../../Rule30/BobbinReachPin.lean)
this holds from command eight. Checking the earlier launch dates gives
the payload result from command two. A [separate prefix proof](../../../Rule30/BobbinReachGuard.lean)
covers the detector's initial transition into its locked state.

This obstruction requires the specified permanent lock. It does not
rule out a different detector capable of waiting for later data, or an
alternative physical representation of a queue. The launch reader is
still responsible for finding the dates.

## Replay

Run from the repository root.

```sh
python3 -m research.bobbin.reach.bobbin_reach 131328
python3 -m research.bobbin.reach.bobbin_reach 131329
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_reach.py' -v
lake build Rule30.BobbinReachResult
```

The [replay](bobbin_reach.py) and [tests](../../../tests/python/bobbin/test_bobbin_reach.py)
evolve the same 34 leading cells as the newborn experiment. They check
the actual receiver input and the later raw head. The reported downstream
01 outcome uses the all-tick Lean theorem.
