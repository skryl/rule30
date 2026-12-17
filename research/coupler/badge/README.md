# An input identifier that survives every clock phase

**Every stationary listener at or east of the starting rightmost
high can identify the input.** Start at the first high and read
6n + 5 consecutive samples for a proposed n-bit input. No strobe,
site index, clock phase, or time since installation is needed.
Exactly the true input passes.

This is a stronger guarantee than [Stamp](../stamp/README.md),
which could identify the input at genuine strobes. The new tests
work at every phase, even at unselected columns on arbitrarily
late and unrelated parts of the orbit. The bits needed to reject
a wrong candidate are bounded by six times the **shorter** input
length plus five.

## Constructing the record

Work in coordinates moving east at speed one, with the rightmost
high at zero. Reading toward the west, coordinate m means m sites
behind that edge. The next value there is the old bit XOR the OR of
the two bits immediately east. In particular, a suffix determines
its entire future independently of anything farther west.

For a reference suffix, call a position a tap if that is where
a time displacement of 2^k first changes the row when read from
the east. The [clock](../../../Rule30/CouplerBadge.lean) includes a distant
dummy high to ensure a finite tap exists at every rank. This high
is only used in constructing the reference. It never enters the
actual record.

* [Orbit](../../../Rule30/CouplerBadgeOrbit.lean) shows that the rightmost
  difference between **any** two ages of this clock must be a tap.
  Factor the difference as an odd number times a power of two.
  The odd multiplier preserves the first changed position.
* Reserve one low immediately behind the edge. Among the next
  three unfilled positions at least one is outside all taps, by
  the [density bound](../../../Rule30/QueueVetoStrideDensity.lean).
  [Slot](../../../Rule30/CouplerBadgeSlot.lean) finds the first such site
  with a bounded search depending only on the recorded prefix.
* Give all three sites low values, except for the chosen site
  which takes the desired bit. A one at that site can never
  look like a zero in another clock phase. The difference would
  then have to occur at a tap after all. The [proof](../../../Rule30/CouplerBadgeWrite.lean)
  allows arbitrary cells farther west.
* To write a data bit, write a zero symbol and the bit. To finish
  write a one symbol. A record for n bits uses 6n + 4 sites behind
  the high. [Word](../../../Rule30/CouplerBadgeWord.lean) proves separation
  through the end of the shorter of any two records.

## The single-column test

At the moment the high reaches the station the region east of it
is blank. Any rightmost discrepancy at depth k arrives at the
station exactly k ticks later. Thus the samples from tick zero
through tick k relative to the first high determine those k+1
edge bits. [View](../../../Rule30/CouplerBadgeView.lean) proves this
for arbitrary age. [Check](../../../Rule30/CouplerBadgeCheck.lean) supplies
a Boolean test on the finite samples for each candidate. It can
be large. A different candidate can require a different number
of samples and a different test.

## In the computing orbit

[Header](../../../Rule30/CouplerBadgeHeader.lean) adds the record after
the raw appendants. [Clock](../../../Rule30/CouplerBadgeClock.lean) proves
the ordinary table reader returns the entire original program.
[Code](../../../Rule30/CouplerBadgeCode.lean) gives one finite installation
with common periodic exteriors. [Result](../../../Rule30/CouplerBadgeResult.lean)
proves both the unbounded live-command invariant and input
recognition at every eastern position.

The fixed Twin compiler retains the genuine westbound 010 packet
of [Current](../current/README.md). The [receiver](../../../Rule30/CouplerBadgeTrial.lean)
uses the **same stationary column** to identify the input and
to detect the packet. Its countdown from wake to arming still
depends on the header and the selected command rank.
[Timing](../../../Rule30/CouplerBadgeTiming.lean) puts this position east
of the starting edge. The countdown exceeds the identifier length.
The marked low drives arbitrarily late reports. A marked high
blocks every selected trial. A [diagnostic flip](../../../Rule30/CouplerBadgeVeto.lean)
at the first clearance blocks every subsequent receipt of that
low while preserving all identifiers at every eastern position.
Ordinary executions have no interventions.

**The remaining problem is authenticating the command.** A
different input can no longer counterfeit this input's history.
A wrong position on the same input may still pass an anomaly
test. The real marker and trial position are externally selected.
There is no fixed local halting detector yet.

## Checks

```sh
lake build Rule30.CouplerBadgeVeto
python3 -m unittest discover -s tests -p test_coupler_badge.py
```

The [independent implementation](coupler_badge.py) enumerates
complete finite orbits for short labels instead of just testing
dyadic displacements. The tests also invert native stationary
column samples from small installations with varied boot and
wake delays. Lean covers all labels, ages and genuine trials.
