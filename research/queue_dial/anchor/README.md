# A queue input with two locally visible ends

The [Sieve](../sieve/) observer takes a stream of bits and an opening signal.
Here both come from the same Rule 30 orbit. No external coordinate origin or
separate reference orbit is supplied.

Let `B = body(w)` use octal digits 4 and 6 for low and high, with the first
queue symbol in the least significant position. Place `1 0^B 11` on blanks
at any translation. The three high cells lie at `J, J+M−1, J+M` for
`M = B+2`. Even the empty input `111` has unique ends. The left end has a
blank west neighbor and either a blank east neighbor or a high second east
neighbor. The right end has a high west neighbor and a blank east neighbor.
Distinct words remain distinct up to translation.

## Receiving the stream at J

* From the right end's eastbound ray, launch one westbound comparison per
  tick. At each step sample the current cell and the next cell west. Compare
  each with the value passed east by the tick-zero comparison on that ray.
* For launch age `A > 0`, write `A = 2^i (2k+1)`. The first differing ray is
  at depth `dᵢ`, strictly increasing with `i`. It keeps a latch for later
  comparisons. Every shallower discrepancy ray has already appeared, first
  at age `2^j` for `j < i`. Count lit rays modulo three up to the discrepancy
  and send a one for residue zero, a zero otherwise.
* A scout starts at J and travels west one site every two ticks. On even
  ticks it passes any result east. It meets comparison A at tick `2M+4A`.
  The bound `dᵢ ≤ M+2·2^i` ensures the comparison has finished. The packet
  reaches J at `3M+6A`. Launch zero never yields a packet.

The opening probe starts two sites west of the right end and moves west
at unit speed. Its first high at tick `B/2` comes directly from J. Continue
west to the scout, return to J, wait two ticks and send a second round trip.
The two returns occur at `3B` and `3M+6B`. The second opens the receiver.
The empty input makes the first trip instantaneous.

## Guarantee and cost

[Anchor.exact, unique and fixed](../../../Rule30/QueueDialAnchorResult.lean)
give one possible report site J. If the first empty queue is at command
`n`, the sole report arrives there at tick `3M + 12·8^n + 6n`. If the
queue never empties there is no report. For the fixed Penta table this
agrees with termination of the encoded two-counter machine.

The probes, comparisons, latches, scout and Sieve filters are external.
They leave the field untouched. Their space grows without bound. After
aligning packet times by `3M`, the stream is common to every input and the
opening selects the phase. An autonomous Rule 30 alarm is still open.

## Replay

```sh
lake build Rule30.QueueDialAnchorResult
python3 -m unittest -v tests.python.queue_dial.test_queue_dial_anchor
python3 -m research.queue_dial.anchor.queue_dial_anchor
```

At translation −37 with input `1` and sole rule `0`, the probe finds
a high at tick 3 at site −34. Live answers arrive at ticks 120 and 792,
then the report at 804. The demo compares all 805 complete rows with the
native runner. With three rules beginning with `01` or `10` and two empty
rules it checks 103 complete rows per run, including the report at 6186.
