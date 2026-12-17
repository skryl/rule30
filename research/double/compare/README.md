# Comparing two dates with a stationary Rule 30 gate

Put two natural numbers into one finite patch. At the first appearance
of `111001010` at sites 0–8, read sites 9 and 10. The pair gives the
order. One tick later **site 9 is zero exactly for equality**.

| Relation | Sites 9 and 10 | Decoded flags | Site 9 one tick later |
| --- | --- | ---: | ---: |
| i < j | `01` | 1 | 1 |
| j < i | `10` | 2 | 1 |
| i = j | `00` | 3 | 0 |

Site 8 is zero at a report, so the local update at site 9 is the OR
of the two wires. Each wire is active low. The full word
`11100101000` recognizes a joint zero on the report tick.
The [Lean proofs](../../../Rule30/DoubleCompare.lean) cover every physical tick.

## Three input encodings

One command takes 64 ticks. The [Python helpers](double_compare.py)
return logical states for the [two-counter compiler](../counter/double_counter.py).
The compiler uses both input values when preparing the physical row,
including the records that will produce the stationary reports.

* **`timed(i, j)`** uses table `0x64e5`. B reports only at tick
  `64*i` and C only at `64*j`. For example, `timed(7, 2)` gives
  (A, B, C) = (11, 7, 2). The first report is C at tick 128 and
  the second is B at tick 448. A [32-case table](../../../Rule30/DoubleScheduleTimed.lean)
  sets the phase from the separation modulo 32. The remaining
  displacement uses whole periods.
* **`scaled(i, j, mask)`** uses B = 30i and C = 16j. The phase is
  fixed for the entire table. Choose any clear bit p among bits 1–15
  and set A = p − 1. The first B and C reports occur at ticks
  `2048*i` and `2048*j`. A flag can persist across commands.
  This covers **65,534 tables**. For `0xfffe` and `0xffff` no state
  can have its first report at a positive tick with both flags.
  The preceding command would need B = 1 and a nonzero phase,
  so C would already be zero. See [the entry proof](../../../Rule30/DoubleScheduleOrder.lean).
* **`pulse(i, j, mask)`** fixes A = 2, B = 30i and C = 16j for
  **every table**. B reports once at `2048*i`. C reports at
  `2048*j` and can also report within 1,024 ticks of that date.
  The joint word appears exactly once if i = j, and never otherwise.
  Read site 9 at `2048*i + 1` for the equality bit. The order table
  above applies to the first two encodings.

## Signed dates and exact limits

After 32 commands the phase returns, B loses 30, and C loses 16.
Adding 30 to B shifts its entire trace by 32 commands without changing
C's trace. Adding 16 to C does the converse. The [signed schedule](../../../Rule30/DoubleScheduleMask.lean)
jumps to any date using at most 31 individual steps. Each zero interval
endpoint takes a [bounded search](../../../Rule30/DoubleScheduleSearch.lean)
over 64 commands independent of the separation. Negative dates describe
the past of the installed state. Only nonnegative dates can fire after launch.

Given A, the table and **any one zero date per counter**, `restore`
recovers the unique state. Start B at zero and negate its value on
its specified date. With that initial B, repeat for C.

The [sharp dwell bounds](../../../Rule30/DoubleScheduleMaskBounds.lean) are two
commands for B and seventeen for C. The latter is attained by (15, 0, 0)
on `0x5555`. The [original table](../../../Rule30/DoubleScheduleBounds.lean)
allows five for C. On (3, 18, 0) C reports on commands 0–4 and B on
19–20. Joint reports are unique on every input exactly when bit zero
of the mask is set. Otherwise (0, 0, 0) gives joint reports at ticks 0 and 64.

**Where feedback is missing.** On any one table compare (2, 0, 0)
and (2, 30, 0). The moving controller starts at the same site and
its entire right half-line agrees on every tick. The stationary gate
outputs different bits at tick 1. Even a test given the controller's
absolute position and that complete future cannot decide joint firing.
A program that uses the full zero result to select later counter
operations remains open.

```sh
lake build Rule30.DoubleCompare
python3 -m unittest discover -s tests -p test_double_compare.py -v
```
