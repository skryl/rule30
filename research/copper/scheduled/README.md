# A scheduled cyclic tag read rings a fixed clock

Pick **one nonempty read in advance**. A single Rule 30 orbit can
now carry that read to column zero. Compare the cell with itself
thirteen ticks later, starting at tick zero and continuing forever.
The first mismatch occurs exactly when the selected read is a one,
after transmission to the receiver. On a zero all comparisons agree
forever. The sampler requires the selected launch age during
preparation. It cannot recognize a mark at an unknown step.

[Issued](../../../Rule30/CopperIssued.lean) proves the sampler for any given
nonempty cyclic tag step. If the index of a first marked source read
is supplied, the corresponding Siren read is one and its next tape
ends in the generated delimiter `0110`. Deciding whether there is
such an index remains open.

## How the contact works

Number commands from zero. For command `m` put `j = 3m`.
At the command's true launch, wait exactly `P × 2^j` ticks, where
`P` is the panel period. The actual cell on the moving ray
`q.tap (j+1)` is low for a one and high for a zero. It is the same
physical test for every surviving tape. This is the first clearance
used by the real pop, before either branch could finish a nonempty
append. The two heads differ on this ray and agree strictly east
of it at every equal elapsed time, even with unrelated suffixes.

Use the [one-bit Canal sender](../../../Rule30/CouplerBit.lean) in phase 4
with its last cell at this ray. Everything to the east is free.
A low launches a packet after 72 ticks. A high locks the sender
quiet, independently of all subsequent eastern data.

## Preparing the western half-line

For each site below the retained ray, in descending order, the
initial value at that site controls its value on the same ray at
the prescribed future time. Inverting this triangular relation
prepares the entire western sender and Canal medium while leaving
all upper rays unchanged. The [splice](../../compass_queue/splice/README.md)
recalibrates lower taps on this new trajectory. The Canal tail
itself gives a witness of change at every dyadic Queue period,
so every deeper tap can still be found by a bounded search.

There is no assumption of a perfectly quiet prehistory. Starting
from a known Canal half-line in any of its thirteen phases, the
inverse Rule 30 recurrence forgets both unknown eastern neighbors
after at most 26 cells. One tick earlier a complete Canal half-line
therefore extends through the next station west. If the sender is
ready at elapsed tick `T`, every station more than `T` links west
is known to have kept time since tick zero. With `n > T` links the
first missing high on a one is at `T + 73 + 129n`.

Choosing `n = T+1` and translating the receiver to column zero
gives the same phase-5 Canal background at and west of zero for
every trial. Beyond a finite patch to the east all cells are zero.
Once the seed is prepared there are no cell edits, timed probes,
clock resets or external instructions.

## What is still missing

The choice of operation and its age enter the preparation. Even
the lower calibration can carry information absent from the raw
row. [Caveat](../../../Rule30/CopperCaveat.lean) proves that for fixed
program, command rank and head, **the selected launch rows are
identical for every surviving suffix** in these moving coordinates.
Different carrier references distinguish the logical suffixes.
This is a genuine physical transmission of one appointed head bit,
with no general autonomous choice of which command to send.

## Retaining the whole tape at the contact

The [deeper construction](../../../Rule30/CopperFlag.lean) removes the
loss of the surviving suffix for one scheduled operation. Put the
boundary at **any rank k at least two past the end of the new
tape**, even counting the entire `0110` production. Every bit of
the original and resulting tapes, including the end tests, remains
readable on the unmodified Queue taps. This includes both alternatives
at the same marked slot with the same arbitrary survivor.

Choose a lower bound A on the delay in panel strobes at least as
large as the cost of the marked append. One common delay D for both
head choices lies in `[A, A + 2^(k+1))`. At that time the physical
bit at tap k is low on the flag run and high on the zero run. The
Canal receiver breaks or stays silent accordingly, including its
entire prehistory. The bit is reached by ordinary Rule 30 evolution.

Why must the contrast reach that deep? The two input launch ages
differ by `2^(j+1)`. Advancing by that amount repeatedly eventually
advances by `2^k`, which complements the chosen tap. Start with a high
by adding a half-period if needed. At some intervening step there
must then be a change from high to low. This supplies the delay.

The transfer time depends on the surviving word. The two initial
western preparations can differ. Even though the whole tape through
this command can be read without recalibration, the sender still
serves a prescribed date, with no uniform protection for every
future write.

## Check the proof

```sh
lake build Rule30.CopperFlag
```

| Module | Result |
| --- | --- |
| [Start](../../../Rule30/CopperStart.lean) | First different ray and equal elapsed time from a command start |
| [Back](../../../Rule30/CopperBack.lean), [Late](../../../Rule30/CopperLate.lean) | Inverse synchronization and uninterrupted receiver history |
| [Plug](../../../Rule30/CopperPlug.lean) | A sender below any prescribed upper trajectory |
| [Witness](../../../Rule30/CopperWitness.lean), [Carrier](../../../Rule30/CopperCarrier.lean) | Every deeper rank on the Canal splice |
| [Ready](../../../Rule30/CopperReady.lean), [Scheduled](../../../Rule30/CopperScheduled.lean) | The exact physical pop bit at a scheduled sender |
| [Indexed](../../../Rule30/CopperIndexed.lean), [Fixed](../../../Rule30/CopperFixed.lean) | The whole preceding chain of commands and fixed exteriors |
| [Issued](../../../Rule30/CopperIssued.lean), [Caveat](../../../Rule30/CopperCaveat.lean) | One prescribed read and the dependency on calibration |
| [Cross](../../../Rule30/CopperCross.lean), [Deep](../../../Rule30/CopperDeep.lean) | One genuine contact arbitrarily far below the active region |
| [Tape](../../../Rule30/CopperTape.lean), [Flag](../../../Rule30/CopperFlag.lean) | Both whole tapes retained through the selected `0110` write |
