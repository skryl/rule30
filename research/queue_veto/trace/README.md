# Every parity write reaches the stationary detector

The [fixed parity sender](../front/README.md) performs n XOR stages.
Each stage first writes its own input bit, then overwrites the same
physical site with the updated accumulator seven ticks later.

The [Lean result](../../../Rule30/QueueVetoTraceResult.lean) shows that each
of these 2n writes, and the initial selector, can reverse the full
detector verdict. In a diagnostic copy, flip any subset of these
writes. On an odd number of flips, a previously quiet orbit has
its first report at the designated tick, and a previously positive
orbit stays quiet forever. On an even number the verdict and first
report time are unchanged. With all switches off, every row is
exactly ordinary Rule 30. None of these edits is part of the
autonomous computation.

## Locations and timing

Let B be the staging tick and j the physical site of the initial
complemented selector at B. Number the suffix bits from k = 0.
At site j − 7(k+1), observe or toggle

* the input at B + 9k + 2, or
* its XOR with the incoming accumulator at B + 9k + 9.

The proof first propagates the switches through the reference
train. At release the entire region west of the incoming bit
equals the corresponding unedited row. This includes both the
blank flight path and the transmitter preparation. The received
bit changes by exactly the parity of the flips. No earlier
stationary report is possible.

The causal statement concerns the parallel XOR chain. There is
still a reserved contact, and the theorem does not assert that the
moving Binary queue itself controls these gates.

## Continuous physical replay

```sh
lake build Rule30.QueueVetoTraceResult
python3 -m research queue_veto_trace
```

The replay starts the gates at tick zero and shortens the flight
to n + 7 ticks. It omits the Binary clock. It constructs the whole
finite patch by inverting each moving column of the western
transmitter, checks a full 533-cell western period, and watches
sites 0 and 1 without a reset through 15 ticks beyond the expected
report. There are 292 cases covering every nonempty label up to
three bits and every combination of switches.

For label 011 the first reused site is 1611. Its writes occur at
ticks 2 and 9. Contact occurs at tick 37. With no changes, the
first **01** appears at tick 5011. Flipping either write suppresses
this report through tick 5026. Flipping both restores it. Infinite
quiet on the original full construction is a Lean result.
