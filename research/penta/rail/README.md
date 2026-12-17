# Wiring the output of one five-phase sweep to the next

[Rail.reloaded](../../../Rule30/PentaRailSource.lean) proves that the fixed
five-rule compiler still works with blank slots, a physical write
register and external reloading between sweeps. This gives the
termination equivalence for every finite two-counter program and
initial state.

**Rule 30 universality remains open.** Each sweep runs autonomously.
An outside operation takes the sampled bits, routes copies to
command positions, and prepares a new western half-row. Detecting a
completely blank generation also requires inspecting an expanding
set of slots. There is no intrinsic alarm for this construction.

## What changed from Print

In [Print](../print/README.md) the installer supplies a specific
instruction sequence for each digit. Here the incoming data are five
pairs of bits. Both polarities are genuine Rule 30 cells. Every
command launch uses a constant or a literal copy of a member of a
pair. The [layout](../../../Rule30/PentaRailCable.lean) uses no decision
about which digit is present. Blanks and real digits occupy exactly
the same space and time.

For a packet at phase p, a command b at −1 gives these two physical
cells.

| Tick since launch | Relative site | Value |
|---|---:|---|
| 7 | 0 | high if b is high or p differs from 4 |
| 8 | −1 | high if b is low and p equals 4 |

[Tap](../../../Rule30/PentaRailTap.lean) and [Band](../../../Rule30/PentaRailBand.lean)
prove the complementary readings for every continuation. If a pair
is (on, off) in that order, the five-launch code
`off off 0 on on` exposes or suppresses the comparison and
subtracts one modulo five. Five repeats print one digit or one
blank. Fixed rotations select the offset.

## A slot

Each input slot has at most one active pair among five. A payload
of m digits gives 3 + m output slots. A blank has no active pair,
so the whole group is blank and the register stays unchanged.

| Pair | Operation if on | Launches regardless of data |
|---|---|---:|
| 0 | Place the phase in slot 0 | 41 |
| 1 | Place the phase in slot 1, then advance by two | 49 |
| 2 | Place the phase in slot 2 | 41 |
| 3 | Advance by one | 8 |
| 4 | Place the phase plus each payload digit | 41m |

The only inputs to the two conditional advances are copies of
the off wires for pairs 1 and 3. They occupy four or two positions
respectively in an eight-command block filled out with ones.
[Semantics](../../../Rule30/PentaRailSweep.lean) proves equivalence after
dropping blanks. Blanks are dropped only in the proof and for
display. The feedback specification retains every slot.

With J the first launch of the input slot, the first output pairs
occur at launches J + 8, J + 49, J + 98, then J + 147 + 41i for
payload digit i. Four further pairs follow each at intervals of five
launches. All measuring sites and times depend only on the lengths.
[The finite installation](../../../Rule30/PentaRailInstall.lean) uses the
same exterior periods as Print.

## The missing physical operation

[Rail.circuit](../../../Rule30/PentaRailLink.lean) verifies the raw readings,
the next command word derived by copying these readings, and the
new register. [Reload](../../../Rule30/PentaRailReload.lean) keeps the entire
nonnegative half of the final frame, including all eight register
cells. It replaces the negative half with the prepared command
tape. Preparing that tape includes the inverse Rule 30 calculation
used in the original loader.

[Rail.boundary](../../../Rule30/PentaRailBoundary.lean) rules out simply
continuing the protected command stream with a common remainder.
Start two registers at phases 0 and 1 with the same input digit 0.
After the sweep the western halves are identical. The next sweeps
need opposite values at command 8, after the identical eight
startup commands of the first slot. Both cannot be supplied by
the common remainder. This leaves other routes open, including
different interfaces that admit writes from the east.

## Verification

```sh
make preload_fast orbit_fast
lake build Rule30.PentaRailSource
python -m research penta_rail 21 3 01-234
python -m unittest discover -s tests -p test_penta_rail.py -v
```

The example produces 30 slots containing 33032 among blanks,
and 6,630 commands for a new installation. The second-sweep
test supplies the measured output pairs to a separate installation
and initializes the packet from the measured phase. The Lean
[iteration proof](../../../Rule30/PentaRailStages.lean) covers any number of
external reloads and preserves the original packet directly.
