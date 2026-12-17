# A generated parity decision with a stationary receiver

For every power of two N ≥ 2, choose N independent letters. The
[eight-rule Track machine](../../../Rule30/QueueDialParityVote.lean) with fixed
payload `00110` consumes an encoding of the letters and issues a
generated decision. An odd number of ones leads to exhaustion. Every
even input runs forever. Changing any one letter reverses the result.

The [physical theorem](../../../Rule30/QueueDialParityResult.lean) uses one
ordinary Rule 30 orbit per input. Watch site zero on every tick from
initialization. The first vertical `010` signals a halt. The receiver
tests one generated voltage while its command is live. It uses no
second circuit to compare the inputs.

This is a restricted construction. The command rank is predetermined.
The placement adds a fixed stride per input high, so the timing itself
contains parity information. The proof does not locate an unforeseen
halt in general.

## How the source computes

Write M = 16N. The installer creates a word of length 1056N − 31.
[Literal](../../../Rule30/QueueDialParityLiteral.lean) gives the two places
for input letter i, starting at zero.

| Track letter index | Stored value |
|---|---|
| 4(148N − 8 + i) + 2 | Original |
| 4(160N − 6 + i) + 2 | Complement |

All other letters are fixed at that width. Each selected letter is
the third bit of `00b0`. There is one trailing zero.
[Two sweeps](../../../Rule30/QueueDialParitySweeps.lean) replace a selected
zero by zero and a selected high by `00110`. Every high therefore
moves the later data by four positions. The input letters come first,
then a repeated marker, then their complemented copies. The two
copies ensure a constant sum of lengths and a constant duration.

* [Bars](../../../Rule30/QueueDialParityBars.lean) proves that every marker
  group `1000` becomes `00110000`.
* [Middle](../../../Rule30/QueueDialParityMiddle.lean) tracks the displacement
  of this repeated group. In the generated word the sample at index
  10M is high exactly for odd weight. With s ones, its relative
  index in the marker is 4(N − s) − 2. For s = N the sample
  is just before the marker in zero padding.
* The [whole word](../../../Rule30/QueueDialParityLayout.lean) has length 17M.
  Successive even sweeps keep every M-th bit. The resulting
  [Duplex](../duplex/README.md) word is `0010001000 b 000000`,
  where b is the generated odd-weight bit.

At rank j = 42624N − 290 all original letters have been consumed.
Odd inputs expose the second ten-letter warning and the tape empties
exactly ten commands later. Even inputs expose a low head on a longer
tape and the source enters a recurrent state.

## Contact inside a live command

Use U = 2⁵⁶. The [clock](../../../Rule30/QueueDialParityClock.lean) adds
`2^k · 4Uk` strobes to the standard binary launch date at each rank k.
The correction depends only on rank. It leaves the voltage periods
and the size of the finite parsing band unchanged.
[Run](../../../Rule30/QueueDialParityRun.lean) proves the resulting unique
physical transition path for arbitrary binary tables.

Let E denote the initial binary age. The [trial tick T](../../../Rule30/QueueDialParityTime.lean)
is the table period times

```
2^j · (4Uj + U + 8) − E + 2^(j+1) · s
```

The placement adds one term per high, with no parity test or forward
queue run. It does schedule one candidate rank using the input width.
The added wait is long enough for every input. [Port](../../../Rule30/QueueDialParityPort.lean)
proves that the raw cell at `19 + 104T` is a whole-period echo of
the actual command voltage and that each intervening echo is still
inside that command.

On a high the receiver first reports at `209T + 43`. On a low the
receiver stays silent forever. In separate diagnostics, flipping
only that one bit either suppresses the report forever or induces
the first report on that date. The ordinary trajectory has no edits.

## Checks

```sh
lake build Rule30.QueueDialParityResult
python3 -m research queue_dial_parity
python3 -m unittest discover -s tests -p test_queue_dial_parity.py
```

Tests check all 276 generated words at widths 2, 4 and 8, the
literal locations at width 16, and selected full command sequences.
The native Rule 30 replay checks the local receiver with a shortened
flight from site 19. Lean verifies the full construction.
