# A stationary zero test for signed sums of products

Two binary input strings set the initial values of two counters, one unit
per high bit. The program decrements both counters until one reaches zero.
Equal counters halt. On a mismatch the machine increments the first
counter forever.

The [eight-phase compiler](../../../Rule30/DoubleRelayBobbinTrackTwo.lean) gives
a fixed cyclic tag table for this program. On **all** input pairs the
compiled queue empties exactly when one fixed Rule 30 alarm occurs.
[Track.stationary](../../../Rule30/CollisionPolynomialTrack.lean) proves the
equivalence for arbitrary string lengths and bit order. Watch sites 12
through 27 for the simultaneous word `0000100011100001`, in increasing
site order. The detector can run continuously without a timer.

This is a direct arithmetic reduction for one table. The Rule 30 program
uses repeated copies of the original bits. The source theorem identifies
the correct answer, without providing a physical simulation of all tag
queue transitions. Extending this result to arbitrary tables or to a
fixed universal interpreter is open.

## How the arithmetic works

A term has a fixed sign and any finite number of input bits. Its value
is zero if any factor is low, otherwise +1 or −1 according to the sign.
An empty product contributes its sign. A polynomial here is a finite sum
of such terms.

[Packets](../../../Rule30/CollisionPolynomial.lean) compute a product from left
to right. The register starts in state 1. A high input issues `MAAAB`,
a low one issues `MAMAB`. Each input controls exactly one packet of
326 sites. The five commands take 1,080 ticks. Either program preserves
state 0. From state 1, a low input produces 0 and a high input keeps 1.
The next factor or sign command uses this live result.

| Closing commands | On 0 | On 1 | Outgoing state |
| --- | ---: | ---: | ---: |
| `MPBPBPBPBPAM` | 2592 | 2652 | 1 |
| `MBNANANANANM` | 2592 | 2532 | 1 |

Each unit of signed value contributes 60 ticks of extra or reduced
travel time. All programs have a nominal cost of 216 ticks per packet.
For a polynomial with value D, distribute its square by concatenating
the factors of every ordered pair of terms and multiplying their fixed
signs. No computed product values need to be loaded. If the resulting
list uses N packets, its actual run takes `216N + 60D²` ticks.

[Alarm](../../../Rule30/CollisionPolynomialAlarm.lean) uses the
[cutoff](../cutoff/README.md) with T = 216N. The stationary pattern
appears exactly once, at tick `T + 96(floor(T/20) + 2)`, if D is zero.
If D is nonzero the detector never matches. The whole initial row differs
from fixed periodic exteriors only on a finite interval. When the original
sum is known to be nonnegative, the theorem `direct` permits omitting
the square.

## Two counters

Take one positive one-factor term per bit of the first word and one
negative one-factor term per bit of the second. Their sum D is the
difference in the number of high bits. For total input length n,
[Size](../../../Rule30/CollisionPolynomialSize.lean) proves that N is exactly
22n². The same western timing region works for every assignment of
these bits. Each input bit controls 2n disjoint packet positions. The
number of copies grows with n.

On inputs `1ᵐ` and `1ⁿ` the answer is positive precisely when m equals n.
Different first-word lengths can always be distinguished by the matching
second word. Hence no finite-state scan of the two original words with
a separator can decide this language. The physical compiler makes
quadratically many packets and the countdown measures an unbounded
delay.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research collision_polynomial 10 1
python3 -m research collision_polynomial 11 1
COLLISION_POLYNOMIAL_FULL=1 python3 -m unittest discover -s tests -p test_collision_polynomial.py
lake build Rule30.CollisionPolynomialSize
```

Both examples use 198 packets and a 1,143,031-cell patch. The first
returns its last register at tick 42,768 and alarms at 248,208. The
second returns at 42,828. Its late arrival misses the window forever.
The replay verifies each running product, the final register and the
first hit through 32 ticks past the deadline. Lean supplies the
all-time result. The separate counter trace stops upon reaching either
halt or the provably growing loop.
