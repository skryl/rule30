# A stored OR changes an unbounded physical spacing

Use one stationary alternating background on **both** sides of a
finite patch. Call a cell a defect if its bit differs from that
background. Measure the distance between the first and last defects.
No reader chooses a future appointment or changes a cell.

Two independently writable cells feed an OR after an arbitrarily
long delay. The result changes the distance, moves into the next
four-cell instruction and controls a second change. Both outcomes
of the second spacing test recur arbitrarily late in the same orbit,
even when the starting payload is empty.

## Row and timing

The background is high on even sites. At site 1 put

```text
1000111010   (001010 repeated 2m times)   00101011100 b 00 q   31 zeros   data   1
```

Append one zero to the data if its length is odd. With m = 2k + 5
for any k ≥ 0, the operand sites are 24k + 82 and 24k + 85. The
final high at R = 57 + 12m + padded data length is a defect.
It moves east by one cell per tick. Both exterior phases are fixed.

The western mark sits at the first disagreement with the alternating
row. At tick T = 12k + 50 the mark is a missing high at A = T − 2.
Writing S = b OR q, the four physical cells beginning at A − 1 hold
`000S`. At T + 1 the cell A + 1 holds S. The next ordinary Rule 30
update writes NOT S at A. For S = 0 the missing high is repaired
and the mark moves two sites east. For S = 1 it remains at A.

| S | Span at T | Span at T + 2 | New four cells | Span at T + 4 |
|---|---:|---:|---|---|
| 0 | R + 2 | R + 2 | 0000 | Different from R + 4 |
| 1 | R + 2 | R + 4 | 0010 | R + 6 |

The new command is `00S0` starting one site before the new western
mark. Its next tick again places S immediately east of the mark.
A zero repairs this mark two ticks after the command. A one leaves
the mark in place and restores `0000`. Thus an additional two sites
of span are gained exactly when the stored bit is high.

* [Load](../../../Rule30/CouplerStripeHaloLoad.lean) and
  [Pins](../../../Rule30/CouplerStripeHaloPins.lean) prove that
  changing an operand changes only its own cell.
* [Memory](../../../Rule30/CouplerStripeHaloMemory.lean) uses the
  [count launch](../../bobbin/logic_return/PrimeSwitchStrip.md)
  and a repeating 20-bit projection of its growing body.
  [Write](../../../Rule30/CouplerStripeHaloWrite.lean) identifies
  both physical commands at the same two times for all four settings.
* [Marks](../../../Rule30/CouplerStripeHaloMarks.lean) proves
  uniqueness of the physical span.
  [Feedback](../../../Rule30/CouplerStripeHaloFeedback.lean)
  proves the second update on any occurrence of the instruction.

## Which controls can predict it?

For every fixed depth, a one-cell change arbitrarily far from both
ends leaves the entire eastern region from that depth onward identical
at **every** tick in coordinates moving with the last defect.
The two spans at T are identical. The spans at T + 2 differ.
[Result](../../../Rule30/CouplerStripeHaloResult.lean) proves these
statements at arbitrarily late common times.

A stronger test allows an arbitrary finite label chosen from the
entire input, the exact initial endpoint, the date and the complete
future of that eastern region. No such predictor can decide every
span query on this family. Fix both inputs low. Increase the count
and shorten the zero padding by a matching amount. For any number
of labels, one more such row can share the same endpoint and eastern
observations. Two different counts give different spans two ticks
after the shorter count reaches zero. At that tick the spans are
R − 6 and R − 8. See
[Lanes](../../../Rule30/CouplerStripeHaloLanes.lean) and
[Split](../../../Rule30/CouplerStripeHaloSplit.lean).

## Recurrence and limits

[Frame](../../../Rule30/CouplerStripeHaloFrame.lean) rules out a
repeated row in the frame moving with the final defect. A repeated
row would force a return of the initial row by invertibility on its
alternating east. But the [ten-bit gate](../stripe/README.md)
at the initial western defect can only return after moving four
sites per tick. [Growth](../../../Rule30/CouplerStripeHaloGrowth.lean)
bounds visits to every fixed depth by the finite number of short
records. The gap therefore tends to infinity.

[Return](../../../Rule30/CouplerStripeHaloReturn.lean) uses the
interior head's growth bound on intervals avoiding a nonzero test.
At arbitrarily late times and arbitrarily far behind the eastern
light front the `0010` command recurs, immediately followed by
`0000`. This gives both outcomes indefinitely.

The delayed OR uses prepared inputs. Recurrence proves later
spacing operations, with no guarantee of fresh independently
addressed operands. The width is not a freely programmable
counter. A controller that reads the interior or stores unbounded
input information is outside the predictor restriction. A universal
simulation and an exact halt pattern remain open.

## Replay

```sh
lake build Rule30.CouplerStripeHaloResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_halo
python3 -m research.coupler.stripe_halo.coupler_stripe_halo 4 --extra 512
```

The [replay](coupler_stripe_halo.py) compares full ordinary rows to
the alternating background and reads both defects independently of
the word calculation. With k = 4 and six data cells, AVX-512 at
ticks 98, 100 and 102 gave spans 221, 221, 222 on the low output
and 221, 223, 225 on each high output. The tests also compare
the native result with a separate scalar light-cone implementation.
