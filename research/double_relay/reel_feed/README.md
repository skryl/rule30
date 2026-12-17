# A third independent input for every NAND turn

The [NAND loop](../reel_nand/README.md) accepts an arbitrary
western stream. Its third input C arrives at a single site next to A.
The packet uses this site to choose the next operation.

| Current C | Next A | Next B |
| --- | --- | --- |
| 1 | NAND(A,B) | A |
| 0 | A | ¬A |

Next C is always the next stream digit. All eight initial triples work
on the same program for any given stream. Setting the initial C and the
stream all high recovers the original NAND loop.

## One literal wire

At visit k take T = 26k and J = −12k. At time T read A, B and C from
J + 3, J + 7 and J + 4. The eight sites beginning at J have little-endian
value 35 + 8A + 128B + 16C. No other site in the packet varies.

Each row of this table describes a different setting of the same
western input. Read the 38-site word at J − 38 through J − 1 in
low-bit-first order.

| Next C | Word at T | Site J − 34 at T | Return command at T + 11 |
| --- | ---: | ---: | ---: |
| 0 | 6408515057 | 1 | 771623 |
| 1 | 6408515041 | 0 | 771637 |

The words differ at exactly **one site**. Twenty-six ticks later the
complement of that site's value occupies J − 8, the next C position.
The fresh digit is independent of the two operands retained by the loop.

At T + 11 the four sites beginning at J − 1 hold one of three values.
Value 6 returns AB = 10, value 3 returns 01, and value 11 returns 11.
At T + 12 the cell at J + 1 is the complement of the returning A.
From T + 11 the corresponding 26-site return command takes 15 ticks
and moves the packet eleven more sites west.

## Causality

1. Flip only J − 34. In the immediate successor packet only C changes.
   The rest of the western program can be disturbed by this edit.
2. Instead flip C alone after it arrives. This leaves the entire program
   intact. On the following return, B always changes, A changes exactly
   when the intervening B is high, and the next incoming C is unchanged.
   This holds after any number of previous turns.
3. At 111, changing any one of A, B, C reverses both the T + 12
   contact and the returning A. Arbitrary individual substitutions at
   every visit preserve the western continuation.

These are separate diagnostic experiments. The ordinary stream requires
no edits. Extending a stream preserves the 38 sites per previous turn
nearest the origin. The inverse compiler depends only on the stream.
Periodic streams admit an eventually periodic western exterior. All
sites from 8 eastward are arbitrary.

The third input is a prescribed stream. The loop has two retained
digits. It does not yet produce an unbounded queue of its own.

## Verification

```sh
lake build Rule30.DoubleRelayReelFeedChange
python3 -m unittest discover -s tests -p 'test_double_relay_reel_feed.py'
python3 -m research double_relay_reel_feed 111 1100101
python3 -m research double_relay_reel_feed 111 1100101 --edit 2 C
python3 -m research double_relay_reel_feed 111 1100101 --port
```

The port experiment flips only the last incoming western literal.
The digit experiment changes the admitted C at visit two and continues.

* [Feed](../../../Rule30/DoubleRelayReelFeed.lean) proves the three-input table,
  middle contact, return and common program prefix.
* [FeedPin](../../../Rule30/DoubleRelayReelFeedPin.lean) proves the western word,
  the literal reading and the isolated edit on one wire.
* [FeedStream](../../../Rule30/DoubleRelayReelFeedStream.lean) proves the arbitrary
  stream, all physical feedback identities, admission and periodicity.
* [FeedChange](../../../Rule30/DoubleRelayReelFeedChange.lean) proves the three
  single-site interventions and actual use of every admitted digit.
