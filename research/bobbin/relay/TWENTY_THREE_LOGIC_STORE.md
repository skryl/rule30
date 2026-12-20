# Two bits in the tail of a Rule 30 marker

Two writes place one independent raw bit each into a finite Rule 30
program. The ordinary orbit reads them in first-in, first-out order
on this fixed schedule.

| Operation | Tick | Site |
| --- | ---: | ---: |
| Set older bit | 0 | −883 |
| Set newer bit | 0 | −1007 |
| Read older bit | 1132 | −521 |
| Read newer bit | 2032 | −829 |

The programmed interval is −2861 through zero with blank exteriors.
Every other cell is independent of both bits. No edits or indirect
decoding are needed. In particular the first output is unchanged when
the later bit changes. The second output is still present when the
earlier bit changes.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_store 10
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_logic_store.py'
```

## Storage and retrieval

A cut in moving coordinates carries a train of Q pulses followed by a
marker. The two inputs choose between local tile sequences `10100000`
and `1200000`, where the digits denote A, B, C respectively. In each
write this changes AB into C. Aligning the template by two initial
steps turns that change into one unsigned bit.

Both choices add seven Q pulses and return the same visible marker
M0. The two choices have different longer trit histories after that
marker. The second write preserves enough of the first history for the
first read to expose the older bit, even though the intervening bit is
independent. The first read itself leaves a longer history that the
second read uses. At each read the bit is also a standard physical
marker M0 or M1, available to other receiver circuitry.

| Stage | Raw rays | Additional Q | Visible marker |
| --- | ---: | ---: | --- |
| Preparation | 840 | 45 | M0 |
| First write | 124 | 7 | M0 |
| Second write | 124 | 7 | M0 |
| First read | 550 | 35 | M of older bit |
| Second read | 1208 | 75 | M of newer bit |

For the reusable interface, begin with *any* nonnegative charge i in
M0 and append the records followed by the ordinary 169-pulse reserve
of any requested continuation. At the cut 2846 rays later and 2028
ticks later the charge is exactly i, the newer marker is live, and
the requested continuation has been restored. The two output times
relative to this unaligned entry are 12 i + 1134 and 12 i + 2034.

The proof is in `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStore*.lean`.
Use `Field.Pair.Trio.Logic.Store.ordinary`, `wiring`, and `finite`
for the physical result, `records`, `read`, and `resume` for an open
continuation, and `store`, `storeAgain`, `releaseFirst`, and
`releaseSecond` for the trit transitions. The certificates are
kernel checked and the simulation is a separate regression test.

This is a two-entry storage and release demonstration. The layout
supplies both inputs and fixes the schedule. There is no general
capacity parameter or proved feedback that makes a readout select
later writes to this same queue. Those would be stronger memory results.
