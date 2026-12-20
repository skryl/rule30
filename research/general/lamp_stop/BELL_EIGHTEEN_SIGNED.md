# From a signed register to an infinite alarm

A generated bit and a tape of signed operations control the
[18-tick memory](BELL_EIGHTEEN.md). If the final signed count is zero,
a fixed 29-cell word appears every 18 ticks forever. A positive count
keeps the detector silent forever. This statement assumes the final
count is nonnegative. There is no bound on the length of the tape or
the magnitude of a positive result.

The stationary detector reads sites −36 through −8, in increasing
order. Its exact word is

```text
10100101111111101100101011001
```

The 28 cells through −9 identify the right phase after activation
and exclude every tick of the input calculation. Site −8 holds the
stored bit. No counter or timing calculation runs in the detector.

## Try the computation

```sh
python -m research.general.lamp_stop.borrow_bell_eighteen_signed 00000
python -m research.general.lamp_stop.borrow_bell_eighteen_signed 00100
python -m research.general.lamp_stop.borrow_bell_eighteen_signed 00100 --edit source
python -m research.general.lamp_stop.borrow_bell_eighteen_signed 00100 --balance
```

The first two runs add the generated bit to zero. Both reach the
same input site at tick 53,484. The zero branch starts ringing at
tick 53,505. The positive branch stays silent. The third run flips
one generated cell at tick 55, site 28,101. Every later alarm in
that run switches to the zero branch. The fourth run adds a second
operation subtracting the same value, so the ring returns after
the longer calculation.

The [replay](borrow_bell_eighteen_signed.py) samples all ticks up to
a requested number of visits. The Lean proofs cover all future time.

## Where the bit comes from

Each record applies a Boolean function to the current bit and a
new literal. When the result is high it changes the timing register
by −1, 0 or +1, in units of a known delay. A final neutral record
clears the Boolean value, leaving the signed count unchanged. The
arrival is on time exactly when the count is zero.

A regular field of neutral commands protects the readout sites
while the source computes. A single contact at site 7 starts the
stationary memory. The western stock is periodic with period 8,370.
Its phase and the finite approach are prepared from the nominal
date. Neither requires the answer or a replay cutoff.

- [GuardCheck](../../../Rule30/LampStopBorrowBellEighteenGuardCheck.lean),
  [GuardPath](../../../Rule30/LampStopBorrowBellEighteenGuardPath.lean)
  and [Guard](../../../Rule30/LampStopBorrowBellEighteenGuard.lean)
  prove all-time detection for an arbitrary delayed pulse.
- [GuardTrial](../../../Rule30/LampStopBorrowBellEighteenGuardTrial.lean)
  keeps the same physical detector after changing a generated bit.
- [Signed](../../../Rule30/LampStopBorrowBellEighteenSigned.lean)
  covers arbitrary positive timing scales, the zero test and the
  effect of one source edit on all reports.

## Application to the eight-phase construction

A second two-record tape complements the input before charging
the register. It rings exactly when the selected bit was high.
[Sample.external](../../../Rule30/LampStopBorrowBellEighteenSample.lean)
uses it at selected position 162,321 on the fixed source.

For a two-counter program and input, halting is equivalent to
**some supplied snapshot k** having a board that rings. At most
one k can ring, but that board then rings forever. Every report on
one such board is a physical event, with an explicit proof that
changing the generated source pin changes the reports.

The outer search over k still chooses separate initial rows. The
receiver does not yet track successive snapshots on one orbit.
For this reason the result leaves universality open.
