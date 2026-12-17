# A finite input identifier travels with the Queue release

[Seal](../seal/README.md) distinguished a pair of eastern column
histories using a bound that grows with both wake times. At a
genuine strobe the delay can be removed entirely. One stationary
column reads a **prefix-free identifier of the starting input**.
A second stationary column gets the westbound 010 signal of the
[Current](../current/README.md) sender. Both operate on the same
eight-appendant computation.

## One input, one word at every strobe

For Track program P and input u, let Q be P followed by a one and
then u. At a strobe, the moving rightmost high reaches a fresh
stationary column. From its first high onward read

```text
8 (length P + length u) + 66 consecutive bits
```

These bits give the same word at every such column, regardless
of the date, current tape, marker depth or echo number.
[Read](../../../Rule30/CouplerStampRead.lean) proves this from the returning
header and the light cone of the column.

[Word](../../../Rule30/CouplerStampWord.lean) proves that no word is a
prefix of another for different Q. To see why, count sites west
from the eastern high. The first disagreement in that direction
moves east at unit speed. The corresponding tick is the first
column discrepancy. Initially the western header boundary has
high bits at offsets 0, 1 and 3. [Marker](../../../Rule30/CouplerStampMarker.lean)
proves that this triple cannot occur on any subsequent eight-site
alignment with a full program header still to its east. Thus
even a shorter label cannot agree throughout its transmission
with a longer one. Equal lengths reduce to equality of the
physical header and then of the encoded bits.

The [reference decoder](coupler_stamp.py) inverts the successive
column samples and the single frame tick of the initial header.
It uses growing work space. The prefix-free property alone gives
no constant-memory decoder.

## One real delivery and the veto

[Rank](../../../Rule30/CouplerStampRank.lean) combines the actual delay
of a command in P with the larger physical period for Q.
[Send](../../../Rule30/CouplerStampSend.lean) proves that a marked low
can deliver a 010 packet at arbitrarily late opportunities. Every
subsequent real launch at least 28 commands later carries it.
For a marked high, every attempt fails the first-anomaly test.
The one-bit diagnostic change at the first clearance prevents
all subsequent reports while leaving their input words intact.

[Result](../../../Rule30/CouplerStampResult.lean) proves the equivalence
for the fixed Twin compiler. For any proposed input label and
any lower bound on the echo number, a qualified trial reports
and matches the proposed label exactly when the simulated
two-counter machine halts and the label is its true compiled input.

**The choice of the marker, pair of positions and valid strobe
is still external.** Searching all eastern positions may include
off-phase waves. The result identifies the input among actual
trials. It does not recognize a genuine trial by itself.

## Checks

```sh
lake build Rule30.CouplerStampWord
python3 -m unittest discover -s tests -p test_coupler_stamp.py
```

The tests run native column samples on small headers and compare
the inverse decoder with their literal cells. The full compiler,
arbitrary marker ranks and all later launches are covered by Lean.
