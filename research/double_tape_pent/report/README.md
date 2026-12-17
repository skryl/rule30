# Five live states and one fixed terminal word

Any finite list of [five-state devices](../overview/README.md)
with at most 47 payload commands each uses the same detector,
period-101 left exterior and blank right exterior as the
[four-state controller](../../double_tape/quad_report/README.md). No waits
or test commands are inserted between passes. End with one
6,566-tick projection of the last physical state.

[Report.output](../../../Rule30/DoubleTapePentReportCode.lean) proves
the following for **every** ordinary tick t on the encoded row.
The 9,698 sites from −9698 through −1 match the detector if and
only if both conditions hold.

* The last state is 0.
* t = 6566 + Σᵢ (5836 + 73 Dᵢ), where Dᵢ is the cost of device i.

The cost limit puts the longest pass at 9,267 ticks. A match
of the detector forbids a five-state opening for 9,292 ticks,
including the instant of the match. The proof reads the first
15 commands of the 41-command [release](../../../Rule30/DoubleTapePentRelease.lean).
[Report.opener](../../../Rule30/DoubleTapePentReport.lean) checks their
285 input cells independently of everything still to be read.
[Seal.bound](../../../Rule30/DoubleTapeSealDelivery.lean) then rules out
every premature hit.

The erasing card is reached 9,696 ticks after the only possible
report time. If that card is reached at time e, the initial patch
covers the integer interval from
`10e − 101 floor((e+304)/5) − 44` through 43. It works on all
five headers and does not depend on the answer.

## A single physical selector

Start in state 0 with a single 6,201-tick literal pass. Read site
−249 at tick 533. When it is zero, state 4 comes back. When it is
one, state 0 comes back. The stationary detector therefore reports
at tick 12,767 exactly in the second case.

[Pent.pin and Pent.switched](../../../Rule30/DoubleTapePentLiteral.lean)
prove the physical read and return after flipping that one bit.
Run `python3 -m research double_tape_pent_report` to compare the ordinary
and flipped observations through 404 ticks past erasure. In the
replay the edit reverses detection for either starting bit.

This is a terminal test on a finite program of supplied devices.
The five states never represent arbitrary natural counters by
themselves. Reusing the written digits of both registers on
arbitrary future instructions is still open.
