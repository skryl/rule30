# Two conditional writes and the third head

The [charged queue](quotient_charge.md) can take a second step
using two more initial sites. The first two steps have a local
signature independent of the time origin and the queue length.
An external reader can recover the entire queue from the times.
Rule 30 itself exposes the next head as a literal bit.

## Queue semantics

The two alternating appendants are `1` and `0`. The paired source
generates a word beginning with two bits `b,d` followed by an
arbitrary suffix `w`. The first command erases `b` and appends a
`1` if it was set. The second erases `d` and appends a `0` if it
was set. So the new queue starts with `w`, followed by both
selected appendants in that order. A third head is guaranteed
when `w` is nonempty.

Write `q` for the little-endian value of `w`, and `A` for the
baseline determined by its length. With seam zero, use a ray
whose physical site at tick `t` is `k(t) = t − 712`. The first
departure time is

```
R = 549 + 68 A + 2176 q + 1088 d + 68 b.
```

On this ray, scan a rolling window of 15 ticks from oldest to
newest. The **first** appearance of either word below ends at
`R`. The two words also distinguish which appendant was written.

| First append | Word |
| --- | --- |
| Empty | `001010100010100` |
| `1` | `101010100101010` |

For the second event, require one of those words to end at the
current or previous tick, and require the cell at `k(t) − 1` to
be low now. The earliest such tick is `S = R + 1 − d`.

| Tick | Physical site | Raw value |
| --- | --- | --- |
| R | k(R) − 1 | Complement of the second head |
| S | k(S) + 1 | Second append flag |
| S + 1 | k(S + 1) − 3 | Third head if the suffix is nonempty |
| S + 2 | k(S + 2) − 3 | Complement of that head |

Flipping the second control at `R` changes `S` by one, changes
the stored second append and preserves the first append and
the entire suffix. In that intervention let `g` be the new
second decision. Then the output value is

```
S − 549 − 68 A = 2176 q + 1088 d + 68 b + (1 − g).
```

The numerical reader takes exactly the known suffix length in
bits from the quotient by 2176, starting at the low bit. It
ignores the old `1088 d` slot. The parity after division by 68
gives the first append flag. Even `S − 549 − 68 A` requests the
second appendant. In an ordinary run `g = d`.

## Replay

```sh
make orbit_fast
python -m research.track.spool.quotient_roll 110 --run
python -m research.track.spool.quotient_roll 110 --run --flip
python -m unittest tests.python.track.test_track_spool_quotient_roll
```

For `110`, the two departure times both equal 710605 and the
stored queue is `010`. With just the second control flipped, the
second time becomes 710606 and the stored queue is `01`. Both
paths expose zero as the third head. The replay samples the
signature at the predicted time. Lean establishes that it never
appears earlier.

## Proofs and limits

Lean modules use the prefix `TrackSpoolQuotientDelayPaceCharge`.

| Suffix | Result |
| --- | --- |
| `RollCheck`, `Roll` | Idle period 4352 and alignment of three neighboring sites |
| `RollGate`, `RollEvent` | Physical gate, one-cell trials and first hit against the reference clock |
| `RollSource` | Two cyclic tag steps, their exact queue contents and the third head |
| `Sign`, `SignSource` | The 15-tick local test and the second event, including interventions |

The local signatures move one site right per tick. There is no
stationary halt detector here. This family uses an exponential
amount of space, and the second output has a different numerical
layout from the original input. Further steps require further
construction. This two-command source demonstrates the queue
operations and has no known role as a universal program.
