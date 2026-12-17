# A count controls recurring access to memory

A marker takes 1,886 ticks to cross a stored zero and 1,932 to cross
a stored one. The records have the same width. At the end of a word
of length n and weight h, the marker has spent exactly 46(41n+h)
ticks in transit. A receiver uses this variable arrival time to
test whether h equals a requested count k.

On a match, the pulse reaches a chosen bit and writes its complement.
On a miss, it encounters a nearer one and clears it. The distance
of that nearer one gives the exact power of two dividing |h−k|.
This happens on the unedited orbit. The receiver is prepared using
only the word length, the requested count and the desired memory
contents. It works for all words of that length.

## Replay

```sh
make orbit_fast
python3 -m research quad_delay 10110 --target 3 --bit 1
python3 -m research quad_delay 10110 --target 1 --bit 1
python3 -m research quad_delay 10 --target 1 --unbounded
python3 -m research quad_delay --check
```

The first two examples have the same data. In both, the marker
arrives at tick 9,568. They differ only in the receiver preparation.

| Requested count | First read or collision | Physical read site | Write |
| ---: | ---: | ---: | ---: |
| 3 | Payload at distance 461, tick 9,798 | 9,337 | 0 at tick 9,799 |
| 1 | Earlier collision at distance 9, tick 9,572 | 9,563 | 0 at tick 9,573 |

The [encoder](quad_delay.py) lists the input bits in increasing
site order. The pulse starts on their right and crosses the last
bit first. Option `--width B` places the payload B rays below the
receiver. The two initial rows for payloads zero and one differ
only on ray −B.

## Timing as a stored count

Ray j is at physical site j+t at tick t. A record uses 2,524 rays.
Both forms are made from the 13-ray and 242-ray paths of the
[hidden tape](../hidden/README.md). Each has the literal input bit at
offset 758. The five-ray marker is `11101` in increasing site order.

Each record keeps the two rays at its lower edge on a common
46-tick clock right up to the crossing. Every lower record is then
back at its original phase. The [crossing certificate](../../../Rule30/Quad/GliderDelay.lean)
checks this for both records and every possible higher continuation.
The marker is restored, so induction gives the transit time for an
arbitrary word. The receiver can recognize the arrival by the first
departure from the clock. It needs no knowledge of h.

To program k, take the reference clock and invert 46(41n+k) ticks
on the intended receiving interval. The requested arrival exposes
the supplied memory. Other arrivals are early or late by 46|h−k|
ticks. The [nearest-one theorem](../../watch_head/contact/README.md) applied to
the reference clock locates the first differing ray. Inversion
preserves this ray as well, so both directions give the same test.

| Exact exponent of 2 in the nonzero difference | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Collision distance | 8 | 9 | 12 | 18 | 19 | 21 |

The distances increase strictly. For 0 ≤ k ≤ n every miss has
distance less than 92n. For any positive B ≥ 92n, reaching B is
therefore equivalent to a match. With a clear path the physical
probe of ray −B reads its initial value at relative tick ⌊B/2⌋,
complementing the observation on even distances. The write is
the literal complement on that ray at relative tick ⌈B/2⌉.

## Which accesses repeat?

The marker and the passed records form a new clock after arrival.
Define level i to have visit spacing

```text
P(n,i) = 2^(2524n+5+i).
```

With the actual upper rays at arrival and a blank lower reference,
let D(w,i) be the distance to the nearest lower one after P(n,i)
ticks. These addresses are computable and strictly increasing,
with i < D(w,i) < 2P(n,i). The following results distinguish
three input conventions.

* **One independently supplied bit and blank exteriors.** Set k = 0,
  choose i ≥ 92n, and put the bit at B = D(0ⁿ,i). The address depends
  only on n and i. At every visit separated by P(n,i), the pulse
  reaches B exactly when all input bits are zero. On a hit the next
  visit reads the previous write. All higher rays return. A separate
  diagnostic theorem allows replacing the write and changing arbitrary
  deeper cells. The next read follows the replacement.
* **Many levels and blank exteriors.** For arbitrary k and a chosen
  maximum level L, use B = 2P(n,L). A match gives recurring read,
  complement and reuse on every level up to L on one orbit. These
  levels start blank. For i ≥ 92n a miss keeps the scan from reaching
  D(w,i) on the stated schedule. This proves an earlier collision.
  Deeper cells can continue evolving.
* **All levels on one orbit.** Option `--unbounded` programs the
  entire lower half-line to be blank on a match. Its left background
  is eventually periodic, with period allowed to depend on n and k.
  The same orbit supports every level. A match supplies a clock whose
  visit number can be decoded to arbitrary precision. During the
  first launch the scan has a collision at positive distance exactly
  on a mismatch. On a match this first scan continues forever.

For blank exteriors, the practical default B = 92n+1 demonstrates
the first read and write. The repeated read of the changed bit
uses the special address above. Even for one full record, the
period bound is too large for a native replay. The [tests](../../../tests/python/quad/test_quad_delay.py)
check complete crossings and first reads, then use the empty-stack
controller for short repeated visits and diagnostic flips. Lean
proves recurrence for arbitrary lengths.

## Verification and limits

Import `Rule30.Quad.GliderDelayRun`. Names are relative to
`Rule30.Quad.Glider.Delay`.

| Modules | Main results |
| --- | --- |
| [GliderLanes](../../../Rule30/Quad/GliderLanes.lean), [GliderDelay](../../../Rule30/Quad/GliderDelay.lean) | `pass` uses bit-parallel kernel checks of all relevant extensions. |
| [Stack](../../../Rule30/Quad/GliderDelayStack.lean), [Input](../../../Rule30/Quad/GliderDelayInput.lean) | `ready`, `Stack.wave`, `first`, `repeats` |
| [Receiver](../../../Rule30/Quad/GliderDelayReceiver.lean), [Phase](../../../Rule30/Quad/GliderDelayPhase.lean), [Guard](../../../Rule30/Quad/GliderDelayGuard.lean) | `reference`, `mismatch`, `selected`, `hit`, `miss`, `finite` |
| [Loop](../../../Rule30/Quad/GliderDelayLoop.lean), [Program](../../../Rule30/Quad/GliderDelayProgram.lean) | `loop`, `substitute`, `independent`, `levels`, `access`, `zeroLoop`, `zeroTest` |
| [Tail](../../../Rule30/Quad/GliderDelayTail.lean), [Run](../../../Rule30/Quad/GliderDelayRun.lean) | `left`, `guard`, `running`, `decode`, `alarm` |

The weight test is repeated with the same input. The reused writes
do not yet select a new weight test or a general next instruction.
The simultaneous unbounded levels use a length-dependent left
period. The collision alarm decides the finite weight predicate.
General autonomous memory operations and Turing universality
remain open.
