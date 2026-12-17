# A one-bit receiver that reuses its queue positions

[Stack](../../../Rule30/TrackStackResult.lean) removes the long mirror timer in
[Cable](../cable/README.md) and the fresh flag from [Next](../next/README.md).
The receiver uses one stationary auxiliary position per initial symbol
and one more for every symbol ever appended. It returns a signal from
the first unoccupied position when an operation leaves the queue empty.

**This is an external reader.** Rule 30 supplies the orbit samples and
the startup event. An auxiliary network supplies the learned marks,
dividers, control, length storage, timing and reply. In particular the
reply at zero is still a message in that network. No physical Rule 30
alarm is established here.

## Which information reaches the receiver?

Use Next's original finite input with both periodic backgrounds zero.
Write L for the number whose octal digits, least significant first,
are 4 for a zero and 6 for a one. Sites −L, −L+2, …, 0 start high.
Take the endpoint −L from the unique initial `001` marker. Site zero
first goes low at generation L+2. A one-site-per-tick message from
there reaches the endpoint at generation 2(L+1).

The sender passes just its high bit to that endpoint at every positive
even generation 2a. It sends low when it finds a fresh mark. Lean proves
the following [paperfolding identity](../../../Rule30/TrackStackScope.lean).

```
p(4m+1) = 0
p(4m+3) = 1
p(2m+2) = p(m+1)
```

Thus the delivered bit sequence is identical for all nonempty inputs.
The input selects a starting age on that sequence. The head obtained
on a later command depends on previous writes and their timing. This
also pinpoints a limitation. A generator of this sequence could replace
the sampled bits at this interface. The computation relies on the
auxiliary network.

## How the positions work

Position i is at site −L−i. Ages on its incoming line arrive at
generation 2a+i. Forwarding by one position takes one tick.

1. Before startup, each position takes the first packet it sees as an
   allocation and passes every eighth packet on, counting that first
   one. The first arrival at i has age 8ⁱ. Exactly the initial
   [number of symbols](../../../Rule30/TrackStackSeed.lean) get positions this
   way. The boot packet starts work at position zero.
2. On command k, the current position k sees packets spaced by F = 8ᵏ
   ages. Read the opening bit and wait for one further arrival on a
   high, three on a low. Pass the selected packet west to position k+1.
   From then on position k permanently passes every eighth arrival.
3. With no write, the next position immediately reads that packet if
   occupied. If empty, it emits the external reply east to site zero.
4. To write a nonempty word, temporarily run each surviving position as
   a divider by eight. Allocate the new positions at the far end. Use
   the first new position to count a fixed number of arrivals determined
   by the appendant. The return message arms each divider to release
   the correct packet at position k+1, the new root.

## Returning just in time

Let c be the age selected in step 2, R = 8F, n the number of survivors
and B the octal encoding of the fixed appendant. The root now gets a
packet every R ages. The first new position gets one every R × 8ⁿ ages.
The target at the root is the packet with age

```
c + R × 8ⁿ × B.
```

If there are no survivors, count B packets directly. Otherwise the first
new position counts B−1 packets and sends a request one position east.
That neighbor has just passed the last packet of the preceding group.
The [timing proof](../../../Rule30/TrackStackTiming.lean) shows the request gets
back after two ticks, strictly before the next arrival. Each intermediate
position counts seven packets of its last group of eight, sends the
request east and returns to ordinary storage. The root counts all eight
and reads the final bit. The [countdown proof](../../../Rule30/TrackStackLast.lean)
gives exactly the target age. [Allocation](../../../Rule30/TrackStackCommit.lean)
also finishes in time.

No position needs to store n, k or the age. The largest local countdown
depends on the fixed table. The span still grows with the cumulative
length written. The time between instructions can grow exponentially.

## Scope and replay

Lean proves that for every nonempty input and every cyclic program,
eventual external report is equivalent to halting. For every two-counter
program and configuration encoded by the fixed interpreter, a halting
input gives exactly one report time and a nonhalting input gives none.
The proofs cover the event protocol and timing. The executable is
checked independently.

```sh
make orbit_fast
python -m research track_stack
python -m research track_stack --literal --until 500
python -m unittest discover -s tests -p 'test_track_stack.py'
lake build Rule30.TrackStackResult
```

The literal option follows the sender's westbound messages one hop at a
time. Both modes advance the receiver one tick at a time. With cyclic
rules `0` and `10`, scalar and accelerated replays agree through 66,000
generations. A visited terminal empty position is included in the count.

| Tape | Boot | First generated head at generation, site | Positions visited | External reply at zero |
| --- | --- | --- | --- | --- |
| 01 | 106 | 1 at 4994, −54 | 6 | 65598 |
| 11 | 110 | 0 at 39554, −56 | 7 | None through 66000 |
