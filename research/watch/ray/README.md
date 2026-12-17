# Reading arbitrarily deep differences between generated store words

Two visits to [the Vault loop](../vault/README.md) can have the same
registers, the same side bit, and any requested number of identical
additional cells. A **common physical reader** can still send them to
different register states. With a fixed final three-cycle, one
produces a first stationary 01 and the other stays silent forever.

The result holds for **every pair of different visits**. The head is
compiled for the pair. It can then accept either of the two payloads
without a change to its left rail. The warm-up makes a specified finite
number of stores before the read. All work on each row happens on a
single uninterrupted Rule 30 orbit with the usual period-155 left wall
and blank right side.

## Two equal side bits give different decisions

```sh
python3 -m research watch_ray 1 3
```

Both examples begin with the same right word. One begins with one
store command and the other with three. The initial left patches put
the same reader at site 23554 when the stores finish. The two payloads
there agree for 156 bits, including all 42 register bits and the side
bit at site 23601.

| Observation | Visit 1 | Visit 3 |
| --- | --- | --- |
| Store completion | tick 748 | tick 2244 |
| Side bit at site 23601 | 1 | 1 |
| End of rightward scan | tick 871 | tick 2367 |
| Sites 23678 and 23679 | 00 | 01 |
| High register at site 23616 | 0 at tick 1052 | 1 at tick 2548 |
| Stationary 01 | first at tick 60083 | silent forever |

The replay checks each tick. It reaches the permanent silence
certificate in the second run at tick 61638. Reading the negated OR
requires one pulse. A 25-cell insert and six additions then take
180 ticks to place the operand in two reusable registers.

```sh
python3 -m research watch_ray 0 2
python3 -m research watch_ray 8 10 --summary
python3 -m research watch_ray 0 1 --map 1230 --ops '?'
```

Visits 0 and 2 have a 75-bit common prefix. Their first differing
symbol occurs after 71 scan ticks. The silent run comes first in this
case. Visits 8 and 10 agree for 672 bits. Their scan takes 552 ticks.
The summary computes the reader without replaying the final guard.
Supplying other Duet tables and accumulator instructions replaces
the fixed final decision.

## The moving read head

At depth t the reader examines offsets 1 and 2 from an origin that
has moved t sites right. The effective symbol is the first bit and
the OR of both bits. If x is the current payload, the whole next
payload in this frame is

```text
H(x) = x XOR ((x >> 1) OR (x >> 2)).
```

It is independent of the left controller. While two symbol histories
agree, a single inverse construction gives the left patch for either
payload and **any** requested continuation. At the first different
symbol the head uses either the first bit or one pulse producing
the negated OR. An optional inverting step makes the combined scan
and load duration even.

The loader inserts 13297139 in 25 cells and applies six ordinary Duet
additions. For *every* payload, with unrestricted bits above the first,
the output state is 3 for a zero input or 1 for a one input. The
three-cycle maps those states to 2 and 1, exposing the input as the
low bit. All other Duet programs can use the same loaded states.

A separate theorem allows direct access to offset 2n in any word
whose lower 2n bits vanish. All more significant bits are free and
the same left patch works for both values of the addressed cell.

## Why the scan terminates on generated words

Fix a wait d and repeat one Vault command with argument one. Write
T for its time and W for its displacement to the left. The side bit
changes every visit. The complete left rail through offset zero is
restored every visit.

1. If two visits at lag m agreed on a sufficiently long right prefix,
   they would give a translated return on a half-row. The spatial
   closing theorem from `PacketSpatial` then gives a period from the
   left through offset 47 and its one-command input cone. The period
   must also hold at the next visit through offset 47. The two visits
   with this one-command separation already agree on the left, so
   they must agree at 47 too. This contradicts the changing side bit.
2. For all lags from 1 through m the resulting sufficient prefix
   length is
   `B = m*(T+W) + 2^(2*m*T) + 47 + T`.
   The bound is independent of the starting visit.
3. Equal effective symbols for u ticks preserve agreement on the
   whole left side through the right-moving origin at tick u. Take
   u equal to B times T. Both stores have advanced B visits, so
   agreement extends through at least B payload cells relative to
   the new, left-moving store origins. This contradicts step 2.
4. Thus some effective symbol differs before B times T ticks. Among
   any 2^k+1 consecutive visits, two agree on their first k payload
   bits. Their first differing symbol must have depth n satisfying
   `k ≤ 2*n+1`. The same construction gives a common physical reader
   for that pair and different stationary decisions.

The bound is very large. The implementation scans directly until
the first different symbol. The proof concerns these generated
words. Arbitrary words can have identical effective histories
forever, as happens for 2 and 6.

## Verification and limits

In `Rule30.Watched.Control.Motion.Vault`, see `no_return` and
`successive`. In its `Ray` namespace see `trace`, `loaded`, `across`,
`shared`, `Probe.encoded`, `Probe.schedule`, `two_visits`,
`arbitrarily_far` and `remote_alarm`. The last three are in
`WatchRayLong.lean` and `WatchRayBit.lean`.

This proves separate access to arbitrarily deep differences in
generated storage. The head depth, the common symbol prefix and the
store counts are compiled for the chosen comparison. An interpreter
repeatedly addressing and updating an unbounded memory from a single
fixed program remains open.

## Writing the readout back into the Vault

`WatchRayStore.lean` proves a further continuation. The fixed
`archive` program uses 614 ticks and a 229-site displacement. It
transfers the loaded high register into the side bit H, returning
both registers to the common 42-bit word. Higher cells are unrestricted.
The result satisfies the Vault invariant, so the supplied continuation
may be the controller of another sequence of store commands. The
`written` theorem covers arbitrary payloads and arbitrary continuation
rails. The Python replay above takes the stationary branch.
