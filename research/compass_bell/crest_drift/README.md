# Path readout with a drifting phase

[Drift.pilotConstruction and Drift.construction](../../../Rule30/CompassBellCrestDrift.lean)
replace passive source replay in the [pilot](../crest_pilot/README.md)
and the [two-residue family](../crest_uniform/README.md).
Each uses its own original encoding and either ordinary detector.
The input, elapsed depth and complete padded source frame are
recoverable from a single finite observation. The new reader
executes no cyclic tag commands and constructs no earlier source
frames. Neither detector uses the reader.

Let L and C be the common unmarked length and population residues
modulo p, and let W be the source width. [Scope](../crest_scope/README.md)
recovers the input w and elapsed period count. The geometric
progression of padded widths determines d. [DriftFrame](../../../Rule30/CompassBellCrestDriftFrame.lean)
proves the following direct lookup for slot i at every live depth d.

1. Start from input position `u = floor(i / W^d)`. An absent
   root gives a gap. Otherwise read its bit and the four residues
   q, r, n, j of u, the initial length, the population and the
   population strictly before u.
2. Visit the d digits of `i mod W^d` in base W from high to low.
   A gap or zero gives only gap descendants. For a one, read
   position k of the appendant at q, where k is the next digit.
   An out-of-range position gives a gap.
3. With t ones strictly before k in that appendant, the child
   carries the bit at k and the four updated residues
   `(r+Lj+k, r+Ln, Cn, Cj+t) mod p`.

The global frame phase starts at zero. Each level assigns it
the previous r and updates r and n by the same two formulas.
Only a single path of d table lookups is needed per output slot,
after recovering the initial bit and residues. The external
observer still does these calculations and backward physical
sweeps. The observation radius can grow without bound.

```sh
lake build Rule30.CompassBellCrestDrift
python -m research compass_bell_crest_drift
python -m research compass_bell_crest_drift --rules 101000,1111110000,101000, --mark 3 --depth 1 10
python -m unittest discover -s tests -p test_compass_bell_crest_drift.py
```

The pilot input `100` at depth 2 yields phase 2 and
`10----------`. The four-phase doubling example at depth 1 yields
phase 2 and `101000--------------`. The replay computes cells
by the paths and compares them to a separate source pass evaluator.
