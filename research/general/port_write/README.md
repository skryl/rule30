# A recurring gate on a growing word

Every 14 ticks an ordinary Rule 30 orbit writes one bit and uses the
new bit as the first operand of the next gate. Two other raw cells of
the current word supply the remaining operands. The controller returns
two cells farther left. The word grows by 16 places and preserves its
entire previous contents in a reversible encoding.

At tick `14k` put `j = 1 − 2k`. Read R, S and T at sites j, j+6 and
j+8. The answer at tick `14k + 14` and site j−2 is

    next R = NOT (R AND NOT S AND T).

All eight combinations can be set by independently choosing three initial
cells, with any finite payload farther right. Later operands come from
the same evolution. The equation holds at **every** visit. Whenever
the next answer is zero, changing just one of the three input cells at
that visit makes it one. These three comparisons are separate diagnostic
orbits. The construction itself uses no edits.

[Physical gate](../../../Rule30/PortWriteGateRun.lean) ·
[One-cell comparisons](../../../Rule30/PortWriteGateChoice.lean) ·
[Exact initial row](../../../Rule30/PortWriteGateLeft.lean) ·
[Memory decoder](../../../Rule30/PortWriteGateRead.lean) ·
[Replay](port_write.py)

## Watch a distant bit enter a decision

```sh
make orbit_fast
python3 -m research port_write --bits 101 --steps 20
python3 -m research port_write --compare 256 --steps 95
python3 -m research port_write --compare 16384 --steps 7434
python3 -m unittest discover -s tests -p test_port_write.py
lake build Rule30.PortWriteGateWitness
```

Start with `111111001` at sites 1 through 9 and zeros farther right.
Compare with a second ordinary run that has one more initial one.
The left half, including every program cell, is identical. The program
is independent of the distance. The replay limit is for observation
only.

| Changed site | First different R | Output site | R without / with the bit | Evidence |
| ---: | ---: | ---: | --- | --- |
| 65 | 238 | −33 | 1 / 0 | Native replay |
| 129 | 938 | −133 | 0 / 1 | Native replay |
| 257 | 1,330 | −189 | 0 / 1 | [Lean and replay](../../../Rule30/PortWriteGateWitness.lean) |
| 513 | 3,556 | −507 | 1 / 0 | Native replay |
| 1,025 | 5,684 | −811 | 1 / 0 | Native replay |
| 2,049 | 12,362 | −1,765 | 0 / 1 | Native replay |
| 4,097 | 25,592 | −3,655 | 1 / 0 | Native replay |
| 8,193 | 55,202 | −7,885 | 0 / 1 | Native replay |
| 16,385 | 104,076 | −14,867 | 0 / 1 | Native replay |

In the last pair all R readings agree through tick 104,062. At that
tick j is −14,865. The nine-site windows are `111111001` and
`111111000`. They differ only at T. A separate replay of the first
row with just that T flipped gives the second answer.

```sh
python3 -m research port_write --steps 7434 --flip 7433 8 | tail -1
```


## What repeats

Number bits of the growing word from zero in order of increasing
site. The starting word is `R11111S0T` followed by any data.
Use the following fixed controller in decreasing site order.

* At sites 0 through −121 take the bits of
  `0x41e20f2c7d80e18b44aed73259ba55`, least significant first,
  padded to 122 bits.
* From −122 outward repeat `1111000001000`. The far right is blank.

The compiler builds two seven-tick instructions. The first loads
the pair 01 just before its final tick. The second uses 10. At the
midpoint the four low bits of memory are always `1010`. At the end,
one of 19 nine-bit words is present. The
[gate proof](../../../Rule30/PortWriteGate.lean) checks the transition on this
set and on the eight starting words. The calculation considers all
incoming bits that can affect these sites. Every farther bit is free.
At a gate about to give zero, the whole nine-cell interface is again
`111111001`.

The [whole word update](../../../Rule30/PortWriteGateRule.lean) has a short
arithmetic form. Let x pack the nonnegative memory indices with
index zero in its low bit. Put

    H(x) = x XOR ((x >> 1) OR (x >> 2))
    F(x) = H applied 14 times to ((x << 16) OR 0xaa5d).

At visit k the word is F applied k times to the initial word. In
particular the higher suffix after discarding the first 16 new
positions is H applied 14 times to the old word. The rightmost one
moves up exactly 16 indices at each return. The controller and raw
word together describe the full row at every return.


## Recovering history from one word

On finite binary words H has a triangular inverse. To retrieve x
from y = H(x), go from the high end downwards using

    x[i] = y[i] XOR (x[i+1] OR x[i+2]).

An optional input format makes the age recoverable without a clock.
Leave the first nine cells alone. Encode the rest by applying H
fourteen times to a zero, the payload, and a terminal one, in that
order. To read a snapshot, discard its first nine bits and invert H
fourteen times. At the initial visit the low bit is zero. At all
later visits the low seven bits are `1010101` and the remaining
bits are exactly the preceding word. Repeat to recover the age,
three original operands and original payload.

```python
from research.general.port_write.port_write import frame, integer, unpack, update

x = integer(frame("101", "10010"))
for _ in range(11):
    x = update(x)
assert unpack(x) == (11, "101", "10010")
```

The [separation proof](../../../Rule30/PortWriteGateSeparate.lean) rules out
merging two such histories even at different ages. There is also a
[literal return](../../../Rule30/PortWriteGateMemory.lean) of each finite
register in the original orbit. If its current width is m, read
every site again translated right by
`2 × 2^max(0,m−3)` ticks and cells, or by any multiple. The gate
continues writing at the left during this time. This clock follows
older records away from the gate.


## Other instructions

The [block compiler](../../../Rule30/PortWriteBlock.lean) permits any number
of literal bits and any nonnegative waiting time. During the wait,
a one at the boundary protects the remainder of the program. At the
last tick two sites a,b determine the write `a XOR (b OR sample)`.
The sample is the adjacent memory bit at that tick. For a one-tick
wait it is the NOR of the first two incoming memory bits. The
literal block appears immediately before the result.

Any [finite script](../../../Rule30/PortWriteSeed.lean) works with the same
period-28 left and blank right backgrounds. For each
[eventually periodic script](../../../Rule30/PortWriteEncoding.lean) there
is one left period shared by every initial word. Each instruction
shifts the boundary left by the total record size and advances time
by its wait plus one. The [history theorem](../../../Rule30/PortWriteHistory.lean)
recovers the whole memory of an earlier visit from a later snapshot
using the initial size bound and elapsed times and displacements.

## Remaining question

The displayed gate has a fixed rule. The stored data supply its
later operands. The long replays demonstrate sensitivity to specific
distant cells. A proof that it can select, modify and reuse arbitrary
records would require a new invariant. The history decoder is an
external computation, and the gate coordinates move. No stationary
halting detector or universal program interpreter follows from these
results.
