# A 25-position clock on the original five-rule Bobbin tape

[Clock](../../../Rule30/BobbinCascadeCycle.lean) ·
[Binary source](../../../Rule30/BobbinCascadePage.lean) ·
[Replay](bobbin_cascade.py)

Keep the original cyclic table `10000, 00100, 01000, 0, 00110`.
Two consecutive generations of its FIFO give a 25-position cycle.
An arbitrary finite string of bits advances this clock once per bit,
independently of their values. In the second generation, the first four
high positions modulo five of each output block identify both its
entering clock position and its bit. All 50 labels are different.

This is a source calculation. The output blocks have variable lengths
and need not be input blocks for the same clock. A reusable program
would have to close that loop. A physical halt alarm on an ordinary
Rule 30 orbit would still require a separate proof.

## Try it

```sh
python -m research bobbin_cascade 01011
python -m unittest discover -s tests -p test_bobbin_cascade.py
lake build Rule30.BobbinCascadeCycle
```

| Bit index | Two cursors | Input | Generated residues |
| ---: | --- | ---: | --- |
| 0 | 00 | 0 | 24001 |
| 1 | 13 | 1 | 401301013 |
| 2 | 23 | 0 | 44141 |
| 3 | 34 | 1 | 1210110 |
| 4 | 44 | 1 | 4011 |

The [residue FIFO](../../forward_loom_bobbin/fifo/README.md) records absolute
positions of ones modulo five. Use 30144 for zero and 30414 for one.
The existing X/Y encoder installs these choices in two sweeps. Two
more sweeps write the displayed blocks. The replay reads those
blocks from the raw five-rule binary execution. Starting at the
first block, decode the first four residues, then skip the length
determined by that label to reach the next block.

The first cursor advances by one for either input. The second
advances by the number of threes in the children of the block.
Swapping the middle two productive digits only changes their order.
In five successive blocks the first cursor cycles, so each of the
six child positions takes the value three once. The second cursor
advances by six modulo five, hence by one. The initial cursor pair
depends only on the input length.

## A compiler test for any positive depth

Stack h successive residue queues in order. Retain the h corresponding
write positions. One step pops a residue from the combined queue and
passes it through all h write positions, updating each and feeding
all children to the next. Append only the final output.

* [Cut](../../../Rule30/BobbinCascadeCut.lean) proves this step commutes with
  one ordinary FIFO pop. [Trace](../../../Rule30/BobbinCascadeTrace.lean)
  proves actual binary exhaustion iff this combined queue empties.
* [Valid](../../../Rule30/BobbinCascadeValid.lean) checks whether a proposed
  starting stack comes from one tape. Try a prefix of each possible
  length as the first generation and regenerate the rest. At most one
  prefix works. The new cursors therefore require no independent input.
* [Clock](../../../Rule30/BobbinCascadeClock.lean) shows a limitation of a fixed
  word repeated unchanged. After 5^h copies the h cursors return.
  Since this number is odd, those cursors alone cannot count modulo
  eight or even toggle a bit at every copy. The argument permits a
  phase encoded in the queue itself or different words in different
  phases. It gives no general obstruction to universality.
