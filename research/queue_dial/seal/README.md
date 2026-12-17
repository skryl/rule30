# A delayed western field with a literal moving queue

A [Seal layout](../../../Rule30/QueueDialSealBoard.lean) takes any finite
cyclic tag program, input tape, delay S divisible by 143, field and
eastern cut d. Through site 9+34S−1 the field must be the unaltered
Flare background of phase 38. The cut is at least 9+34S.

The [finite patch](../../../Rule30/QueueDialSealPatch.lean) has a fixed
143-cell periodic western exterior and blank eastern exterior. The
literal flattened program and tape begin at site d−S. At S ordinary
ticks the prescribed field is present at every physical site below d.
The same site 2 can be watched from tick zero, including the seam.
[Shift](../../../Rule30/QueueDialSealShift.lean) preserves either a permanent
quiet clock or a specified first double zero after this delay.

The [moving clock](../../../Rule30/QueueDialSealClock.lean) decodes the
initial age from the literal tape. It reads every command in order
with the Binary observer. For each live command the parse is unique
and there is a unique positive wait to the next one. The stride P
depends on the combined program and tape length. Whenever P divides
S, the entire installation can equivalently be computed backwards
under the blank eastern drive from the field followed by the program
and tape. No forward run enters that version of the encoder.

## A common diagnostic

Suppose a field bit at stage tick t and physical site z satisfies

    z−t ≤ d ≤ z−t+k.

If command k has yet to arrive, changing just that bit destroys
every tape parse at address k on the original date. This also holds
for all later commands. The rightmost change moves one cell east
per tick. The affected site lies above the tap for the low k+1
bits. A reparse at the same address must agree there, since every
tape at address k has the same age modulo 2^(k+1).

[Edit](../../../Rule30/QueueDialSealEdit.lean) proves this implication.
It is a test for whether the field participates in an authenticated
read. It does not show that the queue generated the field or that
the changed bit is the unique moving head.

[Bobbin depth comparison](../depth/README.md) instantiates this
interface with a real generated append and a position-independent
detector.
