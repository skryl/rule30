# A stationary clock that changes after a generated child

[Alternate.installation](../../../Rule30/HiddenTileIvyOscillator.lean)
gives a finite Rule 30 patch between periodic exteriors. Site 0
has a primitive clock period P = 194945. Input 00 keeps this clock
forever and never launches a marked child. Input 01 starts with a
miss and then produces a marked child on every subsequent return.

Compare each tick at site 0 with the tick one period earlier.
For input 01 only **two comparisons ever fail**. A single change
to the first occupied writer or its generated child delays both
failures by exactly P ticks.

| Event | Original 01 | With the first veto |
| --- | ---: | ---: |
| First surviving child at site 1733 | 211020 | 405965 |
| First failed comparison at site 0 | 219428 | 414373 |
| Second failed comparison at site 0 | 219462 | 414407 |
| First tick in the final periodic suffix | 24518 | 219463 |

The suffix starts at the **earlier** end of the comparisons plus
one tick after the final discrepancy. The Lean predicate
`broken r t` compares times t and t + P. The table dates a failure
by the **later** time when an observer has both samples. Both initial
and final rhythms admit no smaller eventual period. The idle 00 and
the opening 01 can have different waveforms.

## Two bits of feedback

The [map](../../../Rule30/HiddenTileIvyAlternate.lean) is
(a,b) ↦ (a OR b, a XOR b). The first bit gives the occupied-child
sample. From 01 the states are 01, 11, 10, 11, 10, … . The last
two have identical complete waveforms at site 0. At any positive
turn k the writer is at site 1640 at time Pk + 15977. The child
is at site 1733 at Pk + 16075. In either diagnostic run a single
reached bit is flipped, then the evolution uses ordinary Rule 30.

* For odd k the turn changes from 11 to 01. The report disappears
  for that turn and all following turns report again.
* For even positive k it changes from 10 to 00. The report
  disappears and all following turns stay silent.

[Alternate.contact](../../../Rule30/HiddenTileIvyLatch.lean) verifies the
raw Queue sites and the second physical bit at site 16863, time
Pk. [Alternate.rearm](../../../Rule30/HiddenTileIvyLatch.lean) proves
that every subsequent report after the edit equals that same bit.
[Alternate.changed](../../../Rule30/HiddenTileIvyLatch.lean) gives the
exact times of all [word matches](../ivy_alarm/README.md),
including those before the edit.

## Why this controls every tick

For any constant map the full site-0 waveforms of two turns can
differ in only three places. At local times 24483 and 24517 they
differ exactly when occupancy differs. At 24616 they differ exactly
when just one packet is 00. This also holds across a writer or
child veto. The comparison uses the revised packet for that turn.

The early part follows from a common
[shield](../../../Rule30/HiddenTileIvyShield.lean) in the outgoing launch.
After the observable pulse the shared western continuation fixes
the [remaining samples](../../../Rule30/HiddenTileIvyAfter.lean).
[Ready.clock and Ready.editedClock](../../../Rule30/HiddenTileIvyClock.lean)
put these pieces together for whole turns.

The [divisibility theorem](../../../Rule30/HiddenTileIvyPrimitive.lean) also
applies to nonconstant control sequences. A comparison 101 ticks
apart must fail at local offset 5 from the wave anchor and succeed
at every offset from 165 through 152899. Any eventual period
incongruent to zero modulo P has a multiple that would move a
required failure into this quiet interval, forwards or backwards.
Thus every eventual period at site 0 is a multiple of P.

This is a recurring singleton Queue experiment with two bits of
mutable state. The first mark here has a fixed date. A growing
queue with an unscheduled first mark remains open.
