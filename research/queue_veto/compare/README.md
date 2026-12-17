# A late equality receiver for a Bobbin head

Two independent sets of literal pins compare n pairs of bits.
The Rule 30 circuit starts with carry one. For each pair (a,b)
it performs three successive operations.

| Ticks | New carry |
| ---: | --- |
| 9 | XOR the carry with a |
| 15 | Take the majority of a, the complement of b, and the carry |
| 9 | XOR the carry with a again |

If the bits agree the middle step passes the current carry. The
two XOR operations cancel. If they disagree the majority equals
a, so the result is zero whatever the incoming carry. Any later
step preserves this failure. The [circuit](../../../Rule30/QueueVetoCompare.lean)
can feed another gate or a prepared continuation. Each pair takes
33 ticks and moves the outgoing site 29 cells west.

## Using the receiver

The [Board](../../../Rule30/QueueVetoCompareBoard.lean) constructor takes the
literal pairs, a Bobbin command number J ≥ 62n+17, an upper bound L
on the tape length at J and any nonnegative offset k. The tape
length and the pairwise comparisons need no computation during
initialization. The program is Bobbin's original five rules. Only
the literal pins depend on the pair values. The constructor uses
inverse Rule 30 drives on a finite patch between fixed periodic
exteriors. No new control is supplied during the evolution.

Write U = 2^(J+16), R = U (1+4(2^L+1+k)). The first test starts
at R−(33n+10). A final gate sends two equal copies of the failure
bit through a blank corridor. An OR gate blocks the local sender
on any failure. Its input arrives at R+4U. The sender is ready
two ticks later, at D. At equality, **01 at sites 0,1** first occurs
at D+72+129(D+1). Otherwise the two sites stay free of 01 forever.
Loss of the 13-tick recurrence at site zero is equivalent.

## Matching an actual source command

To relate the selector to a Bobbin source path, prove three facts
for the chosen input.

1. The queue stays nonempty through command J.
2. Its head there is one exactly on pairwise equality.
3. Its current length is at most L.

The [clock](../../../Rule30/QueueVetoCompareClock.lean) and
[launch proofs](../../../Rule30/QueueVetoCompareTime.lean) then give every
physical command through J. The simulated path uses the initial
tape age. The patch constructor does not evaluate that age.
The first test occurs later than the genuine launch and the
computed bit crosses the same moving head tap with its exact raw
value. [Changing the launch cell](../../../Rule30/QueueVetoCompareEdit.lean)
invalidates every parse with that old head and changes the later
crossing. Independently, [changing the crossing](../../../Rule30/QueueVetoCompareVeto.lean)
prevents every report. The unmodified path uses neither change.

The [summary](../../../Rule30/QueueVetoCompareResult.lean) also gives a
sufficient arithmetic criterion for the local response to finish
strictly before the next command. This device has one width-dependent
scheduled opportunity and redundant literal pins. Identifying the
matching source command and connecting its value to eventual
exhaustion remain separate obligations for each application.

## Check

```sh
lake build Rule30.QueueVetoCompareResult
python3 -m unittest discover -s tests -p test_queue_veto_compare.py
python3 -m research queue_veto_compare 0101 1101
```

The finite replays shorten the preparation and flight delays.
They check each literal gate input, all intermediate values, the
sender, the report and two separate vetoes. Lean covers the full
physical schedule and all-time silence.
