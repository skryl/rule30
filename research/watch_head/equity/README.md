# A recurring equality test that switches which amount grows

Choose any two natural numbers `U ≥ V` and a finite list of two-bit
commands. One Rule 30 orbit implements the following transition forever.
The station index `r` starts at the initial U. The first user command
is installed there.

| Test | U after the visit | V after the visit | Next station | Ticks |
| --- | --- | --- | --- | --- |
| U > V | U | V + 1 | r | 46 |
| U = V | U + 1 + NOR(A,B) | V | r + 1 | 3,818 |

Every visit starts with the same physical test. The next visit reads
the **changed difference**. In particular, after a gain of one the next
V step returns to equality. After a gain of two it takes another V step.
A fixed continuation supplies `01` on even stations and `00` on odd
stations when the user commands run out. Both amounts grow without bound.

This is a restricted computation. U and V share a clock. After the
first equality their difference stays in the range 0 to 2. The commands
are read in order and ultimately repeat. General independent counters,
a return to earlier commands and universal computation remain open.

## Physical representation

Use the [tally tape](../../quad/tally/README.md) with one probe card followed by one
gain card per station. Its marker passes a station in
`3864 + 46 NOR(A,B)` ticks. At tick 3,818 of a passage the next station
is already usable in the ordinary waiting phase. Exactly one or two
46-tick waits remain there.

The upper half of the raw input is a [hidden bank](../../quad/hidden/README.md).
Write a 1 in blocks 0 and `u₀ + 3` where `u₀` is the initial U.
All other blocks are zero. Put the 38-cell low marker immediately to
its left. Toward the left, the first `u₀` stations hold `10`.
Install the requested commands and the fixed continuation below them.
Prepare the actual input patch by running this raw row for
`3818 u₀ + 46 v₀` ticks. This linear preparation ends with all requested
commands intact. The input patch has the same two outward background
words for every choice of amounts and program. Their lengths are 10,096
on the left and 372 on the right.

At a visit let `T = 3818 r + 46 V` and `K = T − 38 − 5048 r`. The
upper bank starts at physical site T. The station occupies sites
`[K − 5048, K)`. All cards from this station onward are in their
original phase. Its marker arrives after exactly `46 (U − V)` ticks.
Each observation below uses a ray offset d, meaning physical cell
`K + t + d` at relative tick t. Let z indicate equality.

| t | d | Value |
| --- | --- | --- |
| 0 | −17, −9 | 0, 0 |
| 2 | −3 | z |
| 20 | −17, −9 | z, 1 − z |
| 21 | −17, −9 | 0, 0 |
| 21 | −11 | z |

The selected scratch ray affects a neighbor on the following tick.
These short writes are distinct from the timing representation of the
amounts. At equality the later control at offset −1,412 reads the gate
result. The gain card receives a copy at offset −2,581 and its timing
determines how soon the next equality can occur.

## Reading one snapshot

The decoder needs a sufficiently large window of the current row.
No previous states, program or elapsed tick are parameters. Scan
downward from a right bound at least `T + 372 (u₀ + 4)` for the last
position differing from its neighbor 372 sites above. The result is
`T + 372 (u₀ + 3) + 328`. Resume three blocks lower and the next
difference is at `T + 328`. Thus both T and the initial station are
known.

For candidate station s use the ray starting at `T − 37 − 5048 s`.
Scan stations from `floor(T/3818)` down to `u₀ + 1` and take the
first one whose ray is zero at any of ticks 0, 46, 92. Default to
`u₀`. No later station can show a marker this early. At any current
station beyond the first, at most two waits remain. At the selected
station, the first zero at a multiple of 46 gives the exact difference
in units of 46. A bound of `u₀ + 2` waits always suffices. These are
finite light-cone calculations on the snapshot. The physical test at
tick 2 operates autonomously. Recover `V = (T − 3818 r)/46` and
`U = V + difference`.

## Causal checks

These are separate one-cell interventions. The ordinary run uses none.

* During a positive visit, forcing the flag to 1 at tick 2 redirects
  the tick-20 write. At tick 3,818 the new state is
  `(V + 1 + NOR(A,B), V, r + 1)`, including the complete waiting tape.
* At equality on `00`, clearing the control at offset −2,581 at tick
  1,955 reduces the gain from two to one. V and the remaining cards
  are unchanged.
* Start with `(U,V) = (1,0)` and command `01`. The lower operand on
  ray −1,380 changes from 1 to 0 at tick 1,081. Replacing that written
  bit by 1 changes the read at 1,148, then the gain on the following
  card. At tick 3,910 the ordinary decoded pair is (2,2) and the
  altered pair is (3,2). At tick 3,912 the two equality signals at
  the very same physical site differ.

## Verification

All results are in `Rule30.HeadEquity`.

* [State and transition](../../../Rule30/WatchHeadEquity.lean),
  [waiting invariant](../../../Rule30/WatchHeadEquityMove.lean) and
  [Engine.step, Engine.run, Engine.nextTest](../../../Rule30/WatchHeadEquityRun.lean)
  establish the dynamics.
* [initial, installed, exteriors](../../../Rule30/WatchHeadEquitySeed.lean)
  establish the input and both fixed backgrounds.
  [Engine.coordinates](../../../Rule30/WatchHeadEquityClock.lean) and
  [Engine.parsed](../../../Rule30/WatchHeadEquityRead.lean) prove decoding.
* [Engine.act](../../../Rule30/WatchHeadEquityPair.lean),
  [redirectedPair](../../../Rule30/WatchHeadEquityForced.lean),
  [Engine.bypass](../../../Rule30/WatchHeadEquityGate.lean),
  [Engine.suppress](../../../Rule30/WatchHeadEquityGain.lean) and
  [Engine.boost, Engine.different](../../../Rule30/WatchHeadEquityRelay.lean)
  cover the literal observations and causal checks.
* [Engine.update, Engine.cycle, Engine.unbounded, Engine.last](../../../Rule30/WatchHeadEquityRepeat.lean)
  combine decoding, physical control and recurrence.

```sh
python3 -m research watch_head_equity 1 0 01 00 11 --steps 10
python3 -m unittest discover -s tests -p test_watch_head_equity.py
lake build Rule30.WatchHeadEquityRepeat
```

The [replay](watch_head_equity.py) uses the ordinary physical light cone
and checks the finite windows of all decoded states on one orbit.
Separate AVX-512 runs checked all 60 cases with `0 ≤ V ≤ U ≤ 4`, each
first command and a following `10`, plus 70 one-cell interventions.
These finite checks supplement the Lean proofs.
