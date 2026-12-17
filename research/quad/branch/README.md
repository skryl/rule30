# A zero test that addresses the next memory operation

The [timing counter](../tally/README.md) and the [lookup reader](../table/README.md)
now work together on one ordinary Rule 30 orbit. The first counter
can start from a [remote memory operation](../rhythm/README.md). Its zero
test addresses one of two literal cells. The selected bit is written
to a third cell, carried forward and used to initialize the next
counter. The compiler can alternate these operations any finite number
of times. After the list ends the recurring reader runs indefinitely.

This is a **destructive comparison**. A later segment receives one
bit of the preceding count. In particular, two positive counts give
the same branch. The number and lengths of the arithmetic segments
are fixed at encoding.

## Example

```sh
python3 -m research quad_branch --pre 40=1 --bit 1 c:inc,t10,dec 01 c:t00
```

The remote write computes `1 XOR 1 = 0`. The first arithmetic segment
starts at zero, increments, tests pair 10, and decrements back to zero.
It sends 1. The table 01 returns its second cell, so the next counter
starts at one. Its probe leaves it positive and the comparison returns
0. The first two instructions of the periodic continuation return
1 and 0.

The trace is `0 1 1 0 1 0`. With `--bit 0` it is `1 0 0 1 0 1`.
The two initial rows differ at a **single cell**.

## Interface

Use moving rays, so ray `j` at tick `t` is ordinary cell `j+t`.
An operation starts at a 38-bit or 42-bit lookup marker carrying q,
with a literal copy of q at `j+5`. It ends at the same kind of marker
farther left. The rest of the program is available immediately.

| Operation | Output | Width | Ticks |
| --- | --- | --- | --- |
| Two-bit lookup AB | A if q is 0, B otherwise | 5,506 | 4,228 |
| Compare a list of L counter instructions | 1 iff q plus their sum is zero | 6,766 + 5,048L | 5,156 + 3,864L |

Arithmetic instructions are `inc`, `dec`, `tAB` and `sAB`. Their
signed changes are +1, −1, 0 and NOR(A,B). At the end of a comparison
the count must be nonnegative. Intermediate negative counts are
allowed. The predicate `valid` uses exactly this condition at each
comparison. The empty comparison `c` is a NOT gate.

## Physical invariant

The first 994 rays convert the selector to a timing marker in
`750 + 23q` ticks. It encounters a gain card whose active cell is q
at ray `j−1051`. The initial count marker appears at `j−3518`
at tick `2682 + 46q`. After i counter instructions the marker is at

```text
k = j − 3518 − 5048i
T = 2682 + 3864i + 46n
```

where n is the running signed count, including q. The nonnegative
probe observations from the counter still apply inside a segment.

For the final comparison set `i = L` and `t = 2682 + 3864L`.
Until t, rays k and k+1 have the same clock for every admissible
execution. At t they are 00 for zero and 01 for positive. The three
rays directly below k have been prepared as 111. Two ticks later
rays `k−3,k−2` carry `[n = 0],1`. The lower region at this time is
the same for both outcomes. A 2,472-tick adapter converts the pair
to a lookup marker. The branch timing is independent of n.

For a following lookup starting at ray h, the literal data cells
are `h−65` and `h−18`. The selected value appears at `h−2748`
after 2,114 ticks. The second half of the lookup carries it to the
next marker. The next comparison then uses that bit at gain.

The compiler prepares the lower continuation by descending
inversion along the shared boundary clock. It does not compute a
branch outcome or supply any later intervention. Its input is the
program and the initial bit. A fixed absolute left background of
period 126,638 and a blank right background suffice for all valid
programs.

## Verification

```sh
lake build Rule30.Quad.GliderBranchSeed
python3 -m unittest discover -s tests -p test_quad_branch.py
```

[The encoder and replay](quad_branch.py) use the existing native
inverse and forward runners when available. [The tests](../../../tests/python/quad/test_quad_branch.py)
also compare the native inverse with a separate temporal-column
calculation. Single-cell flips in the tests are diagnostic.

Main results in `Rule30.Quad.Glider.Branch` include the following.

* [Entry.compare](../../../Rule30/Quad/GliderBranchClock.lean) and
  [Signal.route](../../../Rule30/Quad/GliderBranchReceiver.lean) prove the
  fixed boundary and the branch into a shared continuation.
* [Machine.step and Machine.exec](../../../Rule30/Quad/GliderBranchProgram.lean)
  prove the program invariant.
  [Machine.marker and Machine.visit](../../../Rule30/Quad/GliderBranchRead.lean)
  give the internal timing and addressed-cell observations.
* [Machine.feedback](../../../Rule30/Quad/GliderBranchControl.lean) covers the
  ordinary comparison, addressed write and next arithmetic launch.
  The same file proves that changing only the zero bit, reloading
  only the two operand bits, or changing only the newly written bit
  gives the corresponding redirected execution.
* [initial, release, forever, tails and independent](../../../Rule30/Quad/GliderBranchSeed.lean)
  give the remote input, recurring continuation, periodic backgrounds
  and one-cell input independence.
