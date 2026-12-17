# A complete construction for aligned marked programs

[Padded.construction](../../../Rule30/CompassBellCrestPadded.lean) inhabits
the project's [Plan.Target.Construction](../../../Rule30/Plan/Pass.lean)
with the identity seed for **every phase-aligned table**. Each
unmarked appendant must have length divisible by the phase count.
The marked rule is unrestricted. Every binary input is admitted,
including the empty word. The construction allows a choice of
one fixed detector for the entire computation.

* The upper detector watches `11101` at sites 13 through 17.
* The lower detector watches `0011` at sites −2 through 1.

Either works alone. Both watch ordinary ticks beginning at zero.
Neither requires a decoder, a checkpoint clock or a later launch.
The first lower report comes 29 ticks after the first upper report.
If the source never reads a one at the marked phase, both are
silent forever.

This completes the plan's interface on a decidable family. Its
unmarked writes preserve a phase invariant. The unrestricted case
and Rule 30 universality remain open.

## What the encoder computes

Use the [Aligned graph](../crest_aligned/README.md) on p phases.
The table and the residue of the initial length m modulo p determine
the admitted phases at each graph depth d. All p sets can be
prepared before the input bits arrive. The graph computes bounded
reachability in the program. No source queue is run to place the
pattern.

Let W be the padded source width, at least two, and let
`M = max(1,m)`. At depth d allocate `M W^d` slots. For each i below
m, copy input bit i into slot i when its phase was admitted by depth
d. Otherwise write zero. Fill the remaining slots with zero. Only
depths 0 through p−1 require installation. The graph proves that
every eventual first report occurs in these depths.

Write each slot b as `0b0`, then append `x0x` for each raw input bit
x. Install the result with [Scope](../crest_scope/README.md).
Let `K(d) = M (1 + W + … + W^(d−1))`, with `K(0) = 0`. The patch
starts at 9, has length `694 + 861 (K(p) + m)`, and has fixed
left and right periods 143 and 2. The patch size is linear in
input length for a fixed table, and can be exponential in p.

[Padded.direct](../../../Rule30/CompassBellCrestPadded.lean) proves that
site 17 physically holds each installed slot i at tick `11+286i`
through the first high slot. Separate diagnostic interventions
on that one site suffice to induce or suppress a report. The
actual simulation never intervenes.

## Checkpoints and passive work

The d-th generation starts at tick `286 K(d)`. Each comparison
interval uses 286 ticks per padded slot in the actual current
frame. The first reporting interval contains both first detector
events strictly before its end. The relation advances across all
silent generations, including infinitely many after the final
installed slot. A generation reads the whole tape present when
it starts. Its number of commands need not equal its duration.

The passive reader receives a finite centered observation only.
A sufficient radius at checkpoint d is

```
703 + 861 (K(p) + m) + 1430 K(d).
```

[Scope](../crest_scope/README.md) reconstructs the installation
word and the elapsed period count from the physical row. The
length and final triples give the initial input. Strict monotonicity
of K gives d. [PaddedRead](../../../Rule30/CompassBellCrestPaddedRead.lean)
then evaluates the padded source transition d times to return the
complete frame. This last source evaluation is external passive
work. It neither drives the orbit nor decides whether a detector
fired. All successful reads on live comparisons are sound at
every radius. No constant radius is claimed.

## Replay

```sh
lake build Rule30.CompassBellCrestPadded
python -m research compass_bell_crest_padded --depth 2
python -m research compass_bell_crest_padded --rules 10,1 --depth 2 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_padded.py
```

Both replays use initial input `10`, mark 1 and 7,582 patch cells.
The first table `(01,1)` yields padded frames `10` and `01--`,
with gaps shown as dashes. The first marked command is 3 and the
detectors report at 583 and 612. The second table `(10,1)` yields
`10`, `10--`, `10------` and continues silently. The Python check
samples a finite horizon and compares the recovered frames against
ordinary command execution. The infinite claim follows from Lean.
