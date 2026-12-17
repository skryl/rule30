# A stationary cycle reader and a moving interpreter on one orbit

[Alto](../../../Rule30/CopperAltoResult.lean) puts a live compiled eight-phase
interpreter and the [Solo](../solo/README.md) meter on the **same ordinary
Rule 30 orbit**. It removes every pin edit during execution. The price
is important. The initial western half-line encodes the entire sequence
of future high-head dates. A finite input patch between fixed periodic
backgrounds is still missing.

## The physical row

* Site 12 starts the literal program header followed by the input tape.
  The right tail is blank.
* Sites 0 through 10 hold the stationary seven-phase meter.
* A block of 524288 initial cells to the west supplies each return.
  At each aligned tick `524288 n`, site −3 is low exactly when the
  preloaded pulse bit is high.
* An external listener samples **only column 0** at offsets 0, 5 and
  7 of every round. It retains one bit across rounds, as in Solo.

[`Alto.script`](../../../Rule30/CopperAltoResult.lean) covers every finite
two-counter program and configuration. Each report corresponds to a
genuine transition from a phase-four singleton at command `40k+20`
to a phase-zero singleton at `40(k+1)`. A nonhalting program gives no
reports. A halting program produces one report for every sufficiently
late forty-command cycle.

## Why there is a real interpreter

The key is the [idle interval lemma](../../../Rule30/CopperAltoDrift.lean).
A run with a gap of at least `d+1` silent rounds cannot repeat in the
east-moving frame after `524288 d` ticks. Such a repeat would make two
consecutive stationary meter words equal to the same part of the idle
supply. Their phases differ. The proof needs agreement only as far west
as the negative of the last tick used in this comparison.

[AltoRay](../../../Rule30/CopperAltoRay.lean) turns this into a finite search for
a changed ray at every doubling of the program period. The genuine
high-head dates [supply gaps of every length](../../../Rule30/CopperAltoSupply.lean).
The [literal layout](../../../Rule30/CopperAltoBoard.lean) therefore supports an
unbounded Queue clock. At each command, `live_word` gives a unique
physical parse, a unique positive transition delay from the physical
header, and a raw head bit on the moving execution. The initial tap
polarity selects one of two skip lengths for that raw read.

[`pin_iff`](../../../Rule30/CopperAltoJoin.lean) pairs each physical low at the
station with exactly the scheduled high reads on this same orbit.
The raw moving read is available by the comparison date. The aligned
station receives its programmed bit 524287 ticks after that date.

## The missing causal connection

This synchronization is established by initialization. The west
supply is built from finite prefixes of the complete high-head
schedule. The initialization itself only uses the ordinary external
Solo reader, and its first `524288 n` western cells use at most the
first `n` bits of the pulse schedule.

[AltoWire](../../../Rule30/CopperAltoWire.lean) locates the limitation exactly.
If two schedules first differ at round `n`, their initial supplies have
their rightmost difference at **−3 − 524288 n**. Two such supplies
agree on the entire west only for identical schedules. Changing the
west to the all-idle supply preserves the same interpreter states and
eliminates every station report, even for a halting program. Thus this
coexistence theorem alone does not transmit an interpreter decision
toward the station. A physical interface or a finite encoding of the
required supplies would be a separate result.

Build with `lake build Rule30.CopperAltoResult`.
