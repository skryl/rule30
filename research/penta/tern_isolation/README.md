# One infinite orbit, and a test for real feedback

[Unrestricted](../../../Rule30/PentaTernInfinite.lean) proves the full Tern
correspondence on **one unedited Rule 30 run** for each counter input.
The moving sample is high at some visit exactly when the source halts.

**The western tape encodes the entire future command stream.**
There is no proof of a periodic background for this tape or of a
stationary alarm on these rows. The actual return of generated data
is a separate issue. [Inert](../../../Rule30/PentaTernIsolation.lean) proves
that *no* change to a late sample can affect any later input pin on
this installation. This is a transcript, and Rule 30 universality
remains open.

## How the finite prefixes fit

The [finite preparations](../tern_window/README.md) need no common
cutoff. Extending an n-visit program leaves **every** site from
−57Tn to the east unchanged, where T is the block count per visit.
[Stability](../../../Rule30/PentaTernStable.lean) follows from the triangular
control loading law, which fixes another 57 cells per block.
For a cell at depth d, use any preparation of at least d visits.
[Agreement](../../../Rule30/PentaTernWest.lean) proves the same value for
every longer one. The eastern continuation beyond the starting
packet is arbitrary, including all zeros.


This pointwise construction is explicit. The finite light cone of
every reading fits inside some stabilized prefix. Thus all the
[Mount](../../../Rule30/PentaTernDelay.lean) equations hold simultaneously
with no commands supplied at runtime. Computing any particular initial
cell is finite, but preparing the whole western half costs infinitely
many such cells and the recipe can simulate arbitrarily many visits.

## How to test a proposed link

Emit at tick 39k+8 on site −18k−1. Replace that cell and as many
cells to its east as desired. At the next 13-tick turn, five ticks
later, the entire western control field still agrees by causality.

[Screen](../../../Rule30/PentaTernGuard.lean) checks each 19-bit control field
on turn m. It tests whether, for all seven adjacent eastern bits
and either western boundary bit, the ten-tick update protects the
part needed by the next control field. When that test passes, equal
western fields remain equal on the next turn. The packet itself
can still change.

[Necessary](../../../Rule30/PentaTernIsolation.lean) gives a search filter.
For a change at that emission to affect the early pin at block j,
at least one turn m strictly between 3k and 3j must fail the test.
A failed test by itself is inconclusive. The finite and infinite
transcript installations pass on every turn. This proof excludes
direct transmission on them, while leaving other installations open.


## Positive control

[Delay](../delay/README.md) delivers a bit to a later pin on a separate
finite installation. [Opening](../../../Rule30/PentaTernExit.lean) proves
that for *every* valid choice of dates and eastern continuation its
last block must contain an unscreened turn. All preceding blocks
are protected.

```sh
make orbit_fast preload_fast
python -m research penta_tern_isolation
python -m unittest discover -s tests -p test_penta_tern_isolation.py -v
```

In the diagnostic flip block 5's output and read block 20.
In both runs the next packet changes at block 6. On the transcript
the early pin at block 20 stays low. On Delay it changes from high
to low while the phase-2 packet arrives intact. The replay finds
unscreened turns 57, 58 and 59 on that second preparation.
