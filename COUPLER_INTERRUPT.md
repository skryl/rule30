# Interrupting a Climb before its terminal date

Every [Climb repair](CANAL_CLIMB.md) with another full cycle ahead
admits two one-cell changes. Start at a cycle boundary with the current
station at site b. The reference trajectory must reach the next complete
Climb header at b+123 sixteen ticks later.

| Change on a separate copy | Consequence, independent of later source data |
|---|---|
| Toggle b+106 | First `01` at b,b+1 after 336 ticks, with the canonical `0xADB` packet |
| Set b+95 high | Lock at b+82 within 61 ticks, keeping b and all western stations silent forever |

The first outcome propagates 41 cells west every 129 ticks. For a
reference preparation of n cycles starting at station 0, either change
works at any cycle k with 0 ≤ k < n, at tick 16k and b = 123k.
The first report back at 0 in the send comparison is at **403k+336**.
The date is independent of the number of later repairs.

At k = 0 each changed row is an ordinary initial configuration. At
k > 0 the one-cell changes are **diagnostic interventions**. The
reference orbit does not toggle its own bit on request. A complete
halt sender still needs an autonomous cause for the change.

## Two or more remaining cycles

With a second full cycle ahead, the two adjacent sites b+105 and
b+106 are always **01**. Each polarity now has a constant write.

| Single change at tick 16k | First report and packet at site 0 |
|---|---|
| Raise b+105 | 403k + 323 |
| Clear b+106 | 403k + 336 |

[Thirty-two reverse steps](Rule30/CouplerInterruptTwoTable.lean)
force the common word `0x32c1` on b+94 through b+107.
[Site b+108 varies](Rule30/CouplerInterruptSharp.lean) even for two
complete cycles. Across b+94 through b+123 there are exactly two
possibilities, `0x239072c1` and `0x384bb2c1`. Both give the same
[earlier return](Rule30/CouplerInterruptRise.lean) on the rising
change, one clock period ahead of the [falling change](Rule30/CouplerInterruptTwo.lean).
The ordinary initial examples and later interventions are independently
[replayed](tests/test_coupler_interrupt_two.py).

## Why four words suffice

The [inverse certificate](Rule30/CouplerInterruptBack.lean) starts
with 216 cells at the next boundary. Left permutivity reconstructs a
previous word for each of four possible eastern pairs. The suggested
preimages are checked by an ordinary forward step. Shortening each
interval may introduce extra possibilities.

[Pulling back sixteen ticks](Rule30/CouplerInterruptSupport.lean)
shows that b+94 through b+121 must be one of `0x1fd69c1`,
`0x39072c1`, `0x84bb2c1` or `0xefd69c1`, low bit first. All
have first byte `0xc1` and opposite bits at b+102 and b+106. Thus
toggling b+106 is equivalent to copying b+102 there.

[Two steps](Rule30/CouplerInterruptAction.lean) place all four words
on the same [projected transition table](Rule30/CouplerInterruptFlight.lean)
for each intervention. The [pulse and lock proofs](Rule30/CouplerInterruptPulse.lean)
allow every farther continuation. [Cycle theorems](Rule30/CouplerInterruptCycle.lean)
apply the result at any unfinished cycle.

[Tests](tests/test_coupler_interrupt.py) reproduce both tables, replay
initial changes and later diagnostic edits, and check finite windows
with Python and the automatic runner. Permanent silence is a Lean result.
