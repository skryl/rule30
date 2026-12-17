# A phase decision becomes a working register bit

A [phase reader](../west/README.md) can now put its Boolean answer
directly into an **arbitrarily high bit of an unbounded register**.
The lower bits receive an independent word. Every four ticks after
release a fixed reversible transition applies to that whole loaded
word, including the answer. The transition is independent of the
gate list, the data and the decision. The original source keeps
evolving on its own side.

Higher protected cells continue to appear on the same orbit. At the
answer's launch rate, the answer controls a signed toggle at the next
protected cell and participates in a signed AND update at the one
after that. The receiver uses one period-28 left background and a
blank right background for finite sources.

The new register and source move apart. The construction reads one
incoming decision. It leaves open how to initiate further independent
reads from the updated register.

## A small run

Take the two right-going source phases numbered 256 and 769 from
the level-nine single-cell register. Their first 23 cells agree. At
tick 12 their visible signals first differ. A 16-tick XOR with the
reference bit distinguishes them, and seven further ticks restore
the receiving register around the answer.

Here a left-going address j means ordinary site j−t at tick t. At
release put either lower bit into address 30. Address 118 receives
the decision. The positions in this table are physical cells.

| Tick | Site of lower bit | Site of answer | Value on answer ray |
|---:|---:|---:|---|
| 35 | −5 | 83 | Decision |
| 43 | −13 | 75 | Complement |
| 51 | −21 | 67 | Decision |
| 59 | −29 | 59 | Complement |

Every combination of the low bit and decision works. The two rows
differ at the answer ray through every intervening tick as well.
[Lean](../../../Rule30/TransitWakeExample.lean) identifies these addresses
by checking the first persistent changes at delays four and eight.

## How the installation works

The [left-edge clock](../../../Rule30/Clock.lean) already gives unbounded
protected bits on a blank left background. The new version also
works after a permanent mark on the [period-28 carrier](../../../Rule30/Carrier.lean).
Use its normal cells up through zero, with a complemented cell at
one and arbitrary continuation. The mark always differs from the
carrier because its immediate predecessor remains zero.

For p a positive multiple of four, compare two left-going frames
p ticks apart. Their first disagreement can only move right. If it
survives p further ticks, its left neighbor must remain zero forever,
since a high neighbor would erase it. Otherwise the agreeing prefix
extends. It cannot extend indefinitely. Two neighboring p-tick traces
determine the adjacent trace on their left. A periodic prefix long
enough for two such pairs to agree at addresses congruent modulo 28
would force the mark to agree with the unmodified carrier.

For each p = 4·2ⁱ this gives a protected address Jᵢ where the bit
complements after p ticks while the whole prefix before it repeats.
Each doubling gives a strictly higher address. The finite search
bound is large. The short certificate used in the replay checks
two consecutive comparisons at the same location.

To load a word, choose a phase of the marked carrier with the desired
lower bits. Leave the bit at Jᵢ free. The static compiler works
backwards from the desired prefix below Jᵢ. Seven zero pulse pairs
in reverse produce fourteen blank workspace cells. The earlier
program evaluates any list of [two-input instructions](../west/README.md)
on the incoming decision, restoring the blank workspace between
them. The final seven ticks bring back the desired prefix while
retaining the answer at Jᵢ. Carrier synchronization makes the
initial patch finite.

## What happens to the stored answer

After release the prefix through Jᵢ equals a phase of the marked
reference register. Choosing the other answer moves the phase by
4·2ⁱ ticks, preserving every physical cell below Jᵢ. Thus all lower
bits follow the same trajectories for either answer. A comparison
between these runs keeps the answer rays opposite forever.

There is a physical update on every tick. In increasing left-going
address order the four cells ending at a protected bit D are

    U  U  0  D

The next D is D XOR U. The following cell eventually holds one, so
a signed copy of the freshly written bit is available one tick
later, two addresses farther right. Its next neighbor performs a
controlled reset using that same value.

The pulses update D at every tick. At the coarser spacing 4·2ⁱ, D
itself becomes a control. After the next two protected locations have
settled, call their bits B and C. The update at that spacing is

    D' = NOT D
    B' = B XOR D XOR u
    C' = C XOR z XOR ((D XOR l) AND (B XOR r)).

The four signs are fixed on a given released orbit. They and the
addresses above Jᵢ may depend on the higher wake. Every finite
assignment to these and subsequent digits recurs. This is an
operation on calibrated phases. It gives no guarantee that changing
D in isolation leaves the higher calibration intact.

## Blank-edge controls and stationary readout

For the original blank-edge clock, the same proof identifies the
existing counter taps. With a single initial live cell, the first
four are 3, 8, 29 and 400. In this case the clock unit is one tick.
At any chosen target one can fix the auxiliary lower bits so that
the twin pulse U gives a signed AND of **any two** specified lower
bits. Both old target values and every finite assignment to higher
register bits recur with each input. A separate one-cell intervention
at a protected bit gives a lasting difference at both edges of its
future cone. The autonomous programs use no intervention.

An external reader using just two neighboring stationary cells can
retrieve all the protected bits that have crossed it. At the original
edge, the samples from tick t through 2t suffice to reconstruct the
crossed part of the left-going register at t. The reader repeatedly
solves Rule 30 for the cell on the left. It needs a growing trace
buffer. This is not a stationary halt detector.

## Verification

Import [TransitWakeExample](../../../Rule30/TransitWakeExample.lean). In
`Rule30.Transit.Wake`, see `Mark.ready`, `Mark.loaded`, `layout`,
`captured`, `deep`, `Written.compute`, `Written.remember`,
`Written.control`, `Mark.carry` and `Mark.free`. The blank-edge
and readout results include `nonlinear`, `Armed.step`, `Rail.cone`,
`reader` and `Written.read`.

    make orbit_fast
    python3 -m research transit_wake
    python3 -m unittest discover -s tests -p 'test_transit_wake.py'

The native runner checks the source, command pairs, gate outputs,
and full recovered prefix for 96 further ticks on both source
phases and both lower words. It also checks the stationary trace
and the separate single-cell example. Python tests include all 16
Boolean commands at both example addresses.
