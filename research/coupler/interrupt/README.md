# Interrupting a Climb before its terminal date

Every [Climb repair](../../canal/climb/README.md) with another full cycle ahead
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

[Thirty-two reverse steps](../../../Rule30/CouplerInterruptTwoTable.lean)
force the common word `0x32c1` on b+94 through b+107.
[Site b+108 varies](../../../Rule30/CouplerInterruptSharp.lean) even for two
complete cycles. Across b+94 through b+123 there are exactly two
possibilities, `0x239072c1` and `0x384bb2c1`. Both give the same
[earlier return](../../../Rule30/CouplerInterruptRise.lean) on the rising
change, one clock period ahead of the [falling change](../../../Rule30/CouplerInterruptTwo.lean).
The ordinary initial examples and later interventions are independently
[replayed](../../../tests/python/coupler/test_coupler_interrupt_two.py).

## Why four words suffice

The [inverse certificate](../../../Rule30/CouplerInterruptBack.lean) starts
with 216 cells at the next boundary. Left permutivity reconstructs a
previous word for each of four possible eastern pairs. The suggested
preimages are checked by an ordinary forward step. Shortening each
interval may introduce extra possibilities.

[Pulling back sixteen ticks](../../../Rule30/CouplerInterruptSupport.lean)
shows that b+94 through b+121 must be one of `0x1fd69c1`,
`0x39072c1`, `0x84bb2c1` or `0xefd69c1`, low bit first. All
have first byte `0xc1` and opposite bits at b+102 and b+106. Thus
toggling b+106 is equivalent to copying b+102 there.

[Two steps](../../../Rule30/CouplerInterruptAction.lean) place all four words
on the same [projected transition table](../../../Rule30/CouplerInterruptFlight.lean)
for each intervention. The [pulse and lock proofs](../../../Rule30/CouplerInterruptPulse.lean)
allow every farther continuation. [Cycle theorems](../../../Rule30/CouplerInterruptCycle.lean)
apply the result at any unfinished cycle.

[Tests](../../../tests/python/coupler/test_coupler_interrupt.py) reproduce both tables, replay
initial changes and later diagnostic edits, and check finite windows
with Python and the automatic runner. Permanent silence is a Lean result.

## Comparing a bit without disturbing the continuation

For any two remaining cycles, the first varying bit at b+108 has
its complement at b+122. Set b+122 to a constant v. This one write
distinguishes the two natural prefixes.

| Value at b+108 | Outcome |
|---|---|
| v | First `01` with a canonical packet at b after 401 ticks |
| Complement of v | Row unchanged at every cell, preserving every future repair |

The [comparison theorem](../../../Rule30/CouplerInterruptRead.lean) applies
at any station b−41j to the west. The packet takes 129j additional
ticks. On the unchanged branch two remaining repairs alone rule out
a report before tick 804+129j. If the reference stays silent forever,
eventual detection is equivalent to equality, with no deadline.

[Both bit values](../../../Rule30/CouplerInterruptReference.lean) occur on
explicit forever-silent references with the same periodic backgrounds.
They use two and three complete repairs followed by a blank tail.
Setting b+122 in the initial patch gives four ordinary runs covering
the truth table. The input bit at b+108 comes from the prepared
continuation, so changing it alone is outside the theorem.

At a later cycle k, this [diagnostic comparison](../../../tests/python/coupler/test_coupler_interrupt_compare.py)
would return to station 0 at 403k+401 on equality. The
[reverse projection](../../../Rule30/CouplerInterruptCompareTable.lean) covers
every two-cycle continuation, and the
[forward proof](../../../Rule30/CouplerInterruptCompare.lean) checks all later
eastern completions. Deriving the comparison write from a running
computation at an unknown date remains open.

## How much information can the comparison bit carry?

The bit at b+108 can carry a choice of phase. Its subsequent values
are constrained. Write aₖ for site 123k+108 at tick 16k on a
reference with n complete repairs and initial station 0.

* If k+4 ≤ n then aₖ₊₁ = 1 − aₖ.
* Hence every aₖ with k+3 ≤ n equals a₀ XOR (k mod 2).
* For n = 3 the first two samples can both be zero. The finite
  eastern input `0x1896739a8016c6f36a3243a7` to `mount(3, east)`
  gives a [verified exception](../../../Rule30/CouplerInterruptEdge.lean).

So the b+122 comparison in the interior of a long repair sequence
can only test a phase fixed by one initial bit and cycle parity. It
cannot obtain a new independent decision each cycle on the same
uninterrupted sequence. The last two-cycle comparison lies outside
this parity guarantee.

The [proof](../../../Rule30/CouplerInterruptParity.lean) starts at the fourth
header and checks [64 reverse steps](../../../Rule30/CouplerInterruptParityTable.lean).
At the first cycle boundary a [tag](../../../Rule30/CouplerInterruptTrack.lean)
records the bit at site 231 and travels back to the initial row. All
surviving prefixes have the opposite bit at site 108.
[Replay and regeneration tests](../../../tests/python/coupler/test_coupler_interrupt_parity.py)
also exercise longer finite preparations.
