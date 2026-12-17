# A terminal test every twenty commands

On the [fixed eight-rule Script interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean),
all finite two-counter programs and inputs use the **same absolute grid**.
Sample each twentieth head starting at command zero. Two consecutive
sampled highs certify that the first sample was already a terminal half
cycle. This exact test works throughout startup as well as during
repeated operation. It needs one bit of history and the command cadence.

There is also a test with no phase setting. From the external command
dates, take each successive gap modulo seven. Two gaps of residue
one, twenty commands apart, certify the same event. A gap starting
at command j ends at j+1, so a pair starting at j becomes known at
j+21. The clock may start at an unknown offset. A twenty-bit shift
register suffices.

## Why this works

The [cost calculation](../../../Rule30/CopperMinuetCost.lean) gives the price
of a complete sweep on n letters. In phase zero it takes 20n commands.
In phase four it costs an extra 8L per high letter, where L is the
payload length. The Script value L = 12,885,098,495 is divisible by
five. Every boundary falls on a multiple of twenty.

For a high at a command divisible by four, the only possible location
is the first position in an eight-bit letter. Intermediate records have
their highs at offsets two or three modulo four. Another such high
twenty commands later must have crossed the sweep boundary. Even from
the last letter that takes at least 8+12n commands. This forces n = 1
and the letter must encode zero. Conversely each singleton zero starts
the next singleton zero twenty commands later, alternating phases
zero and four. These are the two halves of the same forty-command orbit.

The [gap proof](../../../Rule30/CopperMinuetInterval.lean) uses the other residue
L mod 7 = 3 and the existing Bell clock arithmetic. A gap has residue one
exactly for a high at phase zero, one or four. Adding twenty advances
the phase by four, so the two accepted gaps exclude phase one.
For the raw-head version alignment matters. An unaligned pair can
occur as early as commands 1 and 21 on a singleton one.

The [universal theorem](../../../Rule30/CopperMinuetScript.lean) is
`Rule30.Copper.Minuet.script`. No qualifying pair occurs on a
nonhalting computation. Every sufficiently late grid test qualifies
on a halting computation. The receiver can retain any unbounded
subsequence of whole tests, provided each retained pair keeps its
command spacing. Deleting pulses from the unlabelled stream before
counting would change that spacing.

## Stationary contacts on compiled Mirror

The [contact theorem](../../../Rule30/CopperMinuetResult.lean) strengthens
[Aria](../aria/README.md) for the actual four-instruction counter
comparison. Every sufficiently late requested rank 20k on a halting
input gives a direct contact. This includes phase-four singleton
returns. Both halves have the same eight-bit queue and the same
launch age. The actual returned head supplies the sender bit, and
the first stationary alarm completes before the next command. In a
separate diagnostic run a flip at that cell suppresses the detector
forever. Swapping unequal counter values keeps the geometry and ruler
shift while silencing the station.

Each requested rank has its own installation. The physical detector
can also fire on earlier requests on a positive input, before a genuine
return. The general pair tests still need an external moving command
reader. Delivering their decisions to one autonomous station for the
whole Script language remains open.

## Checks

`lake build Rule30.CopperMinuetResult` checks the Lean proofs.
`python3 -m unittest discover -s tests -p test_copper_minuet.py`
replays 186 small source runs with the same two payload residues and
compares both command clocks against the literal tape. These finite
tests do not construct the large universal table.
