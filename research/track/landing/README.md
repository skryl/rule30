# Every command reaches every station phase

A fixed choice of residue modulo 143 can accept one authentic physical
copy of **every** command of the [eight-rule interpreter](../uniform/README.md),
even the first command. This works both for a fixed spatial grid and for
the moving phases of the Flare background. The selected copies have the
correct order and timing for the [triplet detector](../triplet/README.md).

The theorem establishes where and when the contact can be made.
**The clocked physical connection remains open.** An external observer
still identifies the 143 valid appointments for each command. A station
cannot automatically distinguish them from other traffic just by
checking phase. The theorem does not install the western cells needed
to accept the bit or transport it to the receiver.

## The 143 copies

Use the literal padded input and tap positions of
[Uniform](../../../Rule30/TrackUniformWalker.lean). Given a command number i,
its selected tick t, physical site x and padded panel period S, put
F = S · 8^i. For each r from 0 through 142, read

    tᵣ = t + 140 F (24 + r)
    xᵣ = x + 140 F (24 + r)

All these positions are on the same right-moving ray of the same
unmodified Rule 30 orbit. The interval between copies equals 35 whole
returns of the ray. [Every copy](../../../Rule30/TrackLandingWindow.lean) has
the same raw bit and clock phase. In fact the entire half-line east of
the contact is identical in the moving frame. This preserves the clear
region of at least 3i + 3 cells immediately east of the bit.

The 24 extra intervals keep windows disjoint. The last sample tick for
command i is strictly **less than the laboratory coordinate** of the
first site for command i + 1. Both sites and times increase, whichever
copy is selected. See the [bounds](../../../Rule30/TrackLandingOrder.lean).

## Two ways to align

* On a [stationary grid](../../../Rule30/TrackLandingCover.lean) the residue is
  xᵣ modulo 143. The step is 140 F. Both 140 and the power of two F are
  invertible modulo 143.
* The [Flare phase](../../../Rule30/TrackLandingBeam.lean) is
  (38 + xᵣ + 39 tᵣ) modulo 143. The step is 40 · 140 F, again
  invertible. Each of the 143 phases occurs exactly once.

For example, fix phase 124 once, independently of the program, initial
counters or command history. Each command has exactly one such contact.
In either convention the projected return dates

    Tᵣ = tᵣ + C − 1 + C xᵣ,    C = 35 · 2²¹

preserve the halt code for any choice of one copy per command. The
[phase-selection result](../../../Rule30/TrackLandingFlare.lean) and
[stationary-grid result](../../../Rule30/TrackLandingHalt.lean) apply to a single
fixed interpreter of arbitrary two-counter programs.

## What the output proof assumes

If the live input at site 17 of the [one-column receiver](../../forward_loom/b75_diagonal/README.md)
reproduces these high arrivals, with quiet samples in the other open
slots, a [stationary alarm](../../../Rule30/TrackLandingReceiver.lean) reports
at some tick exactly when the program halts. It repeats forever after
a positive verdict. The receiver contains the clock and match state.
The sender must still supply the samples. The [Courier](../../track_chime/courier/README.md)
can realize this propagation speed for one isolated bit. Compatible
launch, repeated transmission and handoff are separate requirements.

## Checks

```sh
lake build Rule30.TrackLandingReceiver
python -m research track_landing --phase 124
python -m research track_landing --word 00100 --phase 124
python -m unittest discover -s tests -p test_track_landing.py
```

The examples compute timestamps with external integer arithmetic and
test every possible residue of the unknown ray offset. The raw cell
equalities and the unbounded order claims are proved in Lean.
