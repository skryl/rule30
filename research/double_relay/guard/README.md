# A written digit drives a second counter and returns to the packet

The [Lean proofs](../../../Rule30/DoubleRelayGuardJoint.lean) are in
`Rule30.Two.Feedback.Five.OutPort`. The construction has two uses.

* On a finite installation, a five-state packet selects a binary
  decrement on an arbitrary-width operand. The actual sign of the
  final digit enters another packet and selects an operation on an
  independent operand. The packet can repeat this process any
  prescribed number of times before the fixed detector.
* On a separate infinite orbit, the same connections work forever.
  Changing one freshly written digit reverses every later packet
  decision. Each fixed bank width admits an eventually periodic
  initial left tail. The right tail is blank.

Both circuits use fresh digits as they move west. The recurring
decision carries one bit. Neither circuit yet returns to a complete
previously modified bank as the next persistent counter.

## The two local connections

In a right-moving frame ray j denotes physical site j+t at tick t.
A guarded command consists of a bit q at ray 0 and a one at ray 1.
The following maps pass a whole unread western tape to the next
operation with no knowledge of q.

[send](../../../Rule30/DoubleRelayGuard.lean) takes an eight-cell packet
in state 2 or 0, packed as 26 or 78. At tick 2, rays 0 and 1 are q
and one, respectively, with q false in state 2 and true in state 0.
At ticks 0 and 1 these rays are the same for both inputs, first
`(0,1)` then `(1,0)`. Those common pairs allow a two-tick triangular
inverse on all negative rays. [transmit](../../../Rule30/DoubleRelayGuard.lean)
precedes this step by an arbitrary five-state map, so any predicate
of a packet is available in 132 ticks.

[write](../../../Rule30/DoubleRelayGuardDigit.lean) takes a guarded input
and the following 22-bit word, least significant bit at ray −22.

```
1941737 + 16*floor(d/2) + 512*(d mod 2)
```

The two bits on rays −18 and −13 hold d from 0 through 3, high bit
first. At tick 11 the **same rays** hold `(d−q) mod 4`. Rays −22
through −19 read `0 1 1 0` in that order. From these four cells
alone, Rule 30 forces the following two-tick readout for either
value of the high digit, independent of all other data.

| Tick | Ray −22 | Ray −21 |
|---:|---|---|
| 11 | 0 | 1 |
| 12 | 1 | 0 |
| 13 | High bit at tick 11 | 1 |

Thus the new high bit becomes the next command. A one-site change
at tick 11, physical site −7, reverses it without disturbing the
guard or any lower cell at the handoff. The step costs 13 ticks
and shifts the command nine cells west. The proof checks all 2,048
combinations of d, q and the eight remaining bits of the cone.

## Two independent binary quantities

For an ordinary bit d the high bit at tick 11 is the borrow and
the low bit is the updated data. [subtract and reroute](../../../Rule30/DoubleRelayGuardTape.lean)
prove the following for every k and every a below `2^k`. Read
successive openings and closings at their own digit dates.

```
opening = a
borrow = q AND [a=0]
closing + q = a + 2^k * borrow
```

A forced sign at any stage changes the entire remaining operation
with the remaining operand fixed. The final sign reverses precisely
when that operand is zero.

[Batch.advance and chain](../../../Rule30/DoubleRelayGuardBatch.lean) connect
these banks. After the 132-tick packet output and k digits, eleven
one-tick shifts and the [65-tick receiver](../../two/five_receiver/README.md)
deliver state 4 for borrow and 0 otherwise. This costs `13*(16+k)`
ticks and shifts the packet `99+9k` sites west. The next predicate
can be any of the 32 functions of the packet. The compiler uses the
predicates, widths and operands, with no list of branch results.

[paired and joint](../../../Rule30/DoubleRelayGuardJoint.lean) specialize the
interface to two independent natural numbers A and B with chosen
widths. Start in state 4 to decrement A. Its underflow selects the
decrement of B. The fixed detector fires exactly once at the common
deadline if both are zero. Otherwise it is silent forever. Starting
in state 3 disables the first decrement, changing only site 7 of
the input packet.

[The station](../../../Rule30/DoubleRelayGuardStation.lean) proves the exact
pulse and fixed exterior. For terminal key 4, put
`N = 108 + sum(16+k)` and `M = N + padding`. The detector date
is `13M+4`. Padding `2048N` always works. The replay uses a
smaller multiple of eight if the 64-site quiet strip passes
`Guard.Clear` through tick `13N`, as permitted by `pulseAt`.

## Reusing a decision forever

[The repeating operation](../../../Rule30/DoubleRelayGuardMotor.lean)
first applies q to a signed digit 2. The result is 1 or 2, so
the new sign is `NOT q`. This sign decrements or holds a fresh
zero bank of k bits. Its final borrow becomes a packet and an
ordinary packet map sends the decision into the next operation.

[The infinite proof](../../../Rule30/DoubleRelayGuardInfinite.lean)
uses the [guarded stream compiler](../../../Rule30/TwoFiveGuardedStream.lean).
For constant k, pass i starts at tick `(210+13k)i` and site
`−(97+9k)i`. The two initial bits share one western tape. The
periodic witness satisfies `transient + period ≤ 2^(420+26k)`
beyond the first `307+22k` cells. This is an upper bound. For the
smaller, single-digit stream, the replay separately finds a
26-bit window repeat after 23,785 cells for all four digits.

At any chosen pass, toggle the sign at the opening tick plus 11
and opening site minus 7. [persistent and opposite](../../../Rule30/DoubleRelayGuardJoint.lean)
prove that all later decisions reverse. The two bank outputs
add to `2^k−1` and the receiver packets are complementary.
No edits occur in the ordinary run.

For example with k=3 and initial q=1, changing just site −131
at tick 260 gives these measurements. The edited column reports
the bank after the diagnostic change.

| Tick | Site | Normal bank | Edited bank | Normal packet | Edited packet |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 249 | −124 | 7 | 0 | 4 | 0 |
| 498 | −248 | 0 | 7 | 0 | 4 |
| 747 | −372 | 7 | 0 | 4 | 0 |

Widths can also follow an arbitrary prescribed sequence. With
width i on pass i and initial q=0, [growing](../../../Rule30/DoubleRelayGuardJoint.lean)
proves outputs `2^(2n)−1` on even passes and zero on odd passes.
This uses a specified infinite input stream. The periodic-tail
claim applies to constant widths.

## Replay

```
lake build Rule30.DoubleRelayGuardJoint Rule30.TwoFiveGuardedAlarm
python3 -m research double_relay_guard 0 13
python3 -m research double_relay_guard 0 0 0
python3 -m research double_relay_guard --repeat 3 3 3 3
python3 -m research double_relay_guard --repeat 3 3 3 3 --edit 1
python3 -m unittest discover -s tests -p test_double_relay_guard.py -v
```

The first run pays 13 down to 12 after the first zero. The second
fires at tick 4567. The last two replays evaluate finite cones of
the infinite motor, with every longer request preserving the
original tape prefix. Tests also sample the written bits and packets
using an independent orbit sampler with different exterior data.
