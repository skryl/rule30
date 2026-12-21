# An all-period obstruction to hidden Q clocks

The pulse on a [Flow](TWENTY_THREE_LOGIC_FLOW.md) boundary is the chronological trit word `Q = 200212201220`. A possible way to inspect a live count would be to let an internal clock change once per Q while passing a clean Q out the other side. A second pulse might then find a different state, even though the supply beyond the clock sees its usual input.

**An exact Q return at arbitrarily large depths prevents this strategy for every fixed finite width.** Lean verifies the assertion for arbitrary internal periods and without any assumed bound on how long it takes the internal state to repeat.

## Statement and consequences

Fix a raw word of `n` rays. Prewinding by `k` pulses means applying the existing inverse-time operation `reserve k`, with incoming history `stack k`. The outgoing history depends only on the fixed word. The hypothesis `Field.Lift.Returns x n` requires exact outgoing equality

```
walk (stack k) x n = stack k
```

for an unbounded set of `k`, always with the same first `n` bits of `x`. It suffices that there are arbitrarily large successful depths. Under this hypothesis the Lean theorems in `Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftResult` give the following conclusions.

* `noLift` shows that every internal trit history repeats after 12 ticks. In particular a hidden 24-, 48- or longer-period trit clock cannot occur.
* `unchanged` shows that every one of the first `n` bits remains unchanged under `reserve k` for every `k`.
* `transparent` gives `reserve k (word ++ s) = word ++ reserve k s` for every continuation `s`.
* With a Q-stable continuation and the fixed input/output contract `Machine.Fixed.Port`, `translation` forces output count `i + c` and constant output control for each fixed initial control. The corollary `noTest` excludes a zero-sensitive output bit or an equal output count on inputs 0 and 1.

The contract in the last statement includes the required continuation agreement. A variable-width field, a field precomputed differently at each depth, or a changed outgoing history can escape the hypotheses. The [bounded aligned test](TWENTY_THREE_LOGIC_ALIGNED.md) is an example. Its time-zero word returns one exact Q and fails the two-Q check. A fixed-time sample of a zero flag is still possible. The obstruction concerns feeding a count-sensitive result back into the specified port.

## Why the certificate works

An inverse-time ray gives one trit at each tick. The trit records the last bit and whether either of the last two bits was high. If the old ray gives `a`, the first bit of the new ray evolves by XOR with the old ray's open flag. Any period of the input therefore gives a period at most twice as long on the next ray. Starting at Q, every finite ray is periodic from its first value, even if the period grows with its distance from the input.

In ordinary chronological order, a pair of adjacent trits on the outgoing history bounds the corresponding incoming trit.

| Outgoing pair | Possible incoming trits |
| --- | --- |
| 00, 01, 22 | 0 |
| 02 | 1 |
| 12, 20 | 2 |
| 21 | 1 or 2 |
| 10, 11 | impossible |

The proof encodes factors as ternary numbers. The kernel checks the following finite implications and then uses induction over an arbitrary number of rays.

1. A set of 110 short forbidden factors is absent on Q. Each predecessor candidate for a forbidden factor contains another forbidden factor. Induction excludes all of them everywhere.
2. Start at the far boundary. Its 16-trit windows belong to a set of 356 backward windows. Two consecutive windows on a ray give 17 known trits. The table above enumerates every candidate 16-trit predecessor. A candidate either contains a forbidden factor, belongs to the backward set, or strictly changes a finite rank on its overlapping 15-trit ends. The rank varies in only one direction, so a periodic ray rules out every strict change.
3. Sweep back from the input. Of the 356 backward windows, a forward-closed subset of 168 suffices. Both binary choices at the next ray are checked. Every surviving 16-trit word agrees with itself 12 ticks later wherever both positions are present.
4. The overlap gives period 12 everywhere. The trit recurrence at the start and end of one period now recovers each original raw bit. This yields the prefix and continuation statements.

The packed certificate in `FieldLiftData` is treated as input to a Lean checker. Each 44-bit slot has a 32-bit key and a 12-bit payload. The generator's graph search, ranking choice, sorting and arithmetic are outside the trusted argument.

## Replay and finite-length calculation

Run `python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_field_lift` to reconstruct the sets and verify the packed rows, including the ranking inequalities. Run `python -m unittest discover -s tests/python/bobbin -p '*field_lift.py'` for the reconstruction and independent checks against the prewinding routine.

The optional `--finite` calculation uses 22-trit windows. This stronger finite bound has **only a computational check**. At a given ray, deleting candidates missing a possible left or right overlap stabilizes after 34 rounds. The surviving 1,969 backward windows permit the same 168 forward windows. Hence the proposed bound for a single exact return is `12 k ≥ 69 n + 24`. The overlap test consumes at most 34 windows at each end and one tick for the neighbor relation per ray. At least three consecutive windows remain after `n` rays. Three 22-trit windows cover 24 ticks, so the period-doubling law would force period 12 everywhere by induction from the initial Q ray.
