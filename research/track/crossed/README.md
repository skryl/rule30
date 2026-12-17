# When an earlier append changes a later slot

For the eight-rule program with P=`11`, one ordinary Rule 30 patch
realizes all generation boundaries 0 through 6 on every nine-letter
input w. The two letters controlling the last three generations are
`a=w[2]` and `b=w[6]`, with zero-based indices. All seven other
letters can vary. Each changes exactly two physical sites. The
program first emits one zero for a zero and two ones for a one.
The following halving sweep retains positions 0, 2, … in the
concatenated output. Whether the first or second copy of b falls
at an even position can therefore depend on the earlier a.

The dependence occurs inside the automaton. At tick 284, changing
the optional copy of a at site 588 can change the second output
at site 1099 at tick 1152. No observer changes a cell in the
ordinary run. Separate single-cell perturbations test which generated
bits feed the output.

## Reproduce

    lake build Rule30.TrackCrossedFlow
    python -m unittest tests.python.track.test_track_crossed
    python -m research.track.crossed.track_crossed 001000100 --all-cuts --backend python

This example has both controlling letters equal to one. Complete
tape lengths at ticks 51, 135, 219, 239, 259, 284 and 1152 are
72, 108, 40, 76, 32, 48 and 16. The source has consumed 376 individual
bits at the last boundary. The CA evaluates whole generations in
parallel. The Python replay compares measured records to a separate
literal cyclic-tag run. The optional cuts run on separate copies.

The Lean theorem `Rule30.TrackCrossed.six` quantifies over all 512
nine-letter inputs. To replay that full finite set independently,

    python - <<'PY'
    from itertools import product
    from research.track.crossed.track_crossed import replay
    for w in map("".join, product("01", repeat=9)):
        replay(w, backend="python")
    PY

## The actual contacts

The two extension lanes of the [variable-length array](../fork/README.md)
move to the west of the other lanes. There are three blank cells
between the two 830-cell strips. Their original positions are
blanked. The new lane origins are 790 and 1623. The patch is
92,104 sites wide for nine letters. Both exterior half-lines are
zero. The initial rule, datum and west preparations never change
during evolution.

| Tick | First slot | Second slot | Raw meaning |
|---:|---:|---:|---|
| 239 | 562 | 1395 | Optional Y high |
| 259 | 563 | 1396 | Optional X high |
| 284 | 527, 528 | 1360, 1361 | Ordinary Y pair |
| 284 | 587, 588 | 1420, 1421 | Optional Y pair |
| 1152 | 378, 590 | 1099, 1311 | X pairs after the halving sweep |

These are absolute sites in the unshifted row. Only one pair is
needed per one-hot letter. The proof also checks all the literal
padding cells. In coordinates j corresponding to site j−t at tick t,
the Y records start their respective pairs at 811, 871, 1644 and
1704. Each uses two zeros from j−171 and eight from j−169.
The two last X pairs each use stride 212 and take their six trailing
zeros from 1145 and 1219 respectively. The comparison drops only
entirely zero records. It never supplies the program, a tape update,
a carry or a retained-index list to Rule 30.

## Why four physical bits suffice to check the dependency

Let f and g denote the optional highs at tick 284. In the unedited
orbit f=a and g=b. With either copy suppressed, the stored letters
are a, then one if f, then b, then one if g. The first output pair
is `(!a,a)`. If f is high, the first copy of b falls at index 2.
If f is low, only a second copy of b can fall there. The second
output pair is therefore

    (f AND NOT b, b AND (f OR g)).

The measured cells at 1099 and 1311 satisfy both formulas in every
diagnostic case. In particular, when a=1 and b=0, removing only
site 588 at tick 284 changes the last four readings from `0110` to
`0100`. When a=b=1, site 1311 remains high if either optional copy
survives and goes low when both are removed.

For each slot the five modes are a zero, a one, or a one with
its optional high removed at tick 239, 259 or 284. All 25 pairs
of modes are checked through 1152. The earlier resets suppress the
subsequent copies too. The third reset changes only the raw Y high
in the already generated row. The final rule depends on that row
even though the original input and all previous signals are unchanged.
The two checks at 284 and 1152 were found by searching finite
orbits. The Lean kernel separately checks the truth tables and
their transfer to the entire row, including the freedom in all
other input letters.

## Scope and proof links

All statements below are in `Rule30.TrackCrossed`.

- `layout` and `bounded` specify the literal finite patch. `input` and `early` check its input bits and first four generations.
- `contacts` and `assemblies` cover the 25 cases. `internal` states the final raw tape directly in terms of the stored records.
- `feedback` relates the two ordinary time slices. `joint_read`, `first_controls_second` and `either` prove the effect of physical resets.
- `six` covers the complete nine-letter calculation. `longer` gives complete boundaries 0 through 4 and source prefixes at 5 and 6 on arbitrary words of length 4t+1 for t≥2.

For longer inputs extra records can contribute at either later
boundary. This construction does not propagate a variable carry
through an unbounded number of slots, perform arbitrary substitutions,
continue indefinitely or generate a fixed halt alarm.
