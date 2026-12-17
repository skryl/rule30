# Independent slot lookup for aligned programs

[Projection.construction](../../../Rule30/CompassBellCrestProjection.lean)
gives a second `Plan.Target.Construction` for every
[aligned table](../crest_aligned/README.md), with the same
[Padded](../crest_padded/README.md) installation, durations
and two fixed detector choices. This decoder calls neither a tag
command nor a source-frame transition.

For a live depth d, [Scope](../crest_scope/README.md) recovers
the installed data and elapsed number of periods from a finite
window. The archive and length determine the original word and d.
To read padded cell i, use the input width W of the padded rules
and write

```
i = root × W^d + remainder.
```

Take the input bit at root. Give it phase `root mod p`, where p
is the number of phases. If the root is absent, return a gap.
Follow the d base-W digits of the remainder from high to low.
At each digit j, a zero or a gap gives only gaps below it. For
a one, read bit j of the current phase's appendant. An out-of-range
digit gives a gap. The child's phase is `(m+j) mod p` for input
length m. Return the final bit or gap. The frame phase is zero
at depth zero and `m mod p` thereafter.

[ProjectionBase](../../../Rule30/CompassBellCrestProjectionBase.lean) proves
that a silent pass gives every output block this common starting
phase. [ProjectionFrame](../../../Rule30/CompassBellCrestProjectionFrame.lean)
proves equality of all cells, gaps and the phase by induction on
the path depth. `Projection.isolated` proves that the selected
cell depends on at most **one original input bit** once the length
and depth are fixed. This is a property of the frame after the
finite physical readout. Recovering that bit from the orbit can
still require a growing observation radius.

The lookup uses external passive work proportional to d table
steps per cell. The detectors use none of it. The one-root property
depends on the alignment condition and gives no universality result.

```sh
lake build Rule30.CompassBellCrestProjection
python -m research compass_bell_crest_projection
python -m research compass_bell_crest_projection --rules 10,1 --depth 2
python -m unittest discover -s tests -p test_compass_bell_crest_projection.py
```

The replay reconstructs `01--` and `10------` respectively, both
starting at phase zero. It cross-checks the recovered cells with a
separate execution of the gap-aware source passes.
