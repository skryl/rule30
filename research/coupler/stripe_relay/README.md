# Two lanes of physical writes from one sparse command

In the [Duplex](../stripe_duplex/) field every slot can act as a receiver.
A pulse crosses an arbitrary number of empty slots, writing two bits at
each. Those very cells become the inputs to the next pair of writes.
A loaded receiver combines the incoming values with its own two bits.
All receivers run simultaneously, with no external selection of the next
slot or cell.

## One long-distance comparison

Use the alternating enclosure from Duplex. Load two independent bits
A,B at sites 29 and 30 and leave the next slot empty. Put a high at
`53+12a` and another at `54+12b` for arbitrary unsigned counts a,b.
The first high after initialization on the ray `34+t` is at
`T = 12+6 min(a,b)`.

In this table, column j is the physical cell at `29+t+j` on row t.

| Tick | j = 0 | j = 1 | j = 2 | j = 3 |
|---|---|---|---|---|
| T | A XOR B | B | 0 | 0 |
| T+1 | A | B | [a ≤ b] | 1 |
| T+2 | A XOR (B OR [a ≤ b]) | NOT B | [a > b] | [a = b] |
| T+3 | A XOR NOT (B XOR [a ≤ b]) | B XOR [a < b] | | |

During the wait from tick 6, the first two cells hold A XOR B and B on
even ticks, A and B on odd ticks. The two updates use ordinary Rule 30.
Timing and position in the table describe where to observe them.

## How the two lanes relay results

Number all slots from zero. Slot i holds a pair at sites
`17+12i,18+12i`. Let j be the next occupied slot east of i, with at
least one empty slot between them. Call its two bits C,D. The above
arrival law generalizes to `T = 6(j−i)`. The two writes occur at T+2
and T+3 on the rays starting from the respective sites of slot i. For an
empty receiver the answers are C and `Z = C AND NOT D`. These two bits
distinguish all three possible commands.

The two input regions for the receiver have exactly 13 sites each. In
the following diagram spaces only separate fields. The first block
starts on the A ray, the second on the B ray.

```text
T−4    U B 0000000000 C       U = A XOR B
T−3    B 00000000 C 1 !C Z
```

* The first block writes `U XOR ((NOT B) AND C)` after six ticks.
* The second block writes `B XOR (C AND Z)` after six ticks.

Each formula is valid for all eight assignments of its three variables
and any cells outside its block. The rightmost site is six sites east
and six ticks earlier than its result. Whenever there are at least two
empty slots before j, those rightmost sites are the preceding receiver's
actual A and B **output sites**. The intervening blank receivers copy both
results in succession. The last receiver may be loaded, so its first
write may either copy or invert a received value or ignore it. Any
number of these paths may coexist in one field.

## Where the chain stops

For a loaded receiver, the first result cannot carry information from
the sender farther west on the same leading light ray. With B high a
high guard blocks it immediately. With B low and A high the next guard
blocks it one tick later. The proof compares ordinary initial fields
that agree west of and through the receiver and have their next command
at the same distance. It leaves later effects and other paths open.

In the finite alternating enclosure the entire eastern pattern of
writes repeats, including all intermediate ticks, with sufficient
period `2^(R+1) × 2` for eastern endpoint R. The western portion on
that same orbit continues to make spacing changes at unbounded depth.
There is no proof that a loaded result leaves on a later pulse to
reprogram an unbounded sequence of other receivers.

## Verification

[Link](../../../Rule30/CouplerStripeRelayLink.lean) proves the two
exact causal cones and identifies the preceding output cells.
[Wave](../../../Rule30/CouplerStripeRelayWave.lean) covers all
intermediate positions. [Stop](../../../Rule30/CouplerStripeRelayStop.lean)
proves the leading-ray limit, and [Result](../../../Rule30/CouplerStripeRelayResult.lean)
contains `Rule30.WriteChain.Relay.parallel` and `repeatComparison`.

    lake build Rule30.CouplerStripeRelayResult
    make orbit_fast
    python3 -m unittest tests.python.coupler.test_coupler_stripe_relay
    python3 -m research.coupler.stripe_relay.coupler_stripe_relay 73 51

The forward replay checks every eligible receiver and both 13-site
blocks. Counts 73 and 51 give 73 participating receivers. Slot 1
receives at tick 318. Use `--sparse` to sample only the endpoints
and contact windows on longer runs. The tests also cover reversed and
equal counts, arbitrary command mixtures, and paired rows at an occupied
receiver. Neither engine alters a running row.
