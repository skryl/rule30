# Fresh controls and data in a recurring Rule 30 gate

Put one repeating word of length 67 on the negative sites. At site zero
put any input word verbatim, followed by zeros. No other initialization
is needed. On every eight-tick round, a generated pulse writes a new
control. That control changes which of the next three data cells can
affect the following result. All the operands come from the same
ordinary Rule 30 orbit.

The following string is read from site −1 toward the west, repeating.

    1000110101000111010100111100010000101010000110011001010101001011110

The theorem covers all finite binary words including the empty one.
The gate moves one site west in eight ticks. There is no stationary
halt detector here. The control has one bit and the data come from
the evolving eastern region. The result leaves open how to program
those data as a cyclic tag queue.

## What happens in one round

At tick T = 8(n+1) set j = −n−1. The packet on j−9 through j−1
is 282 in little-endian order, with a zero at j. Let a through f
be the actual cells on j+1 through j+6. Define the output h as follows.

* For a = 0, h is zero exactly when b = c = 0 and d = 1.
* For a = 1, h is zero exactly when b = 1 and either c differs
  from d or c = d = 1 with e = f = 0.

Seven ticks later sites j−2 through j hold 1, the complement of h,
and 1. The middle site is the pulse. The next ordinary update writes
h at site j. This is exactly the next control a. No test values or
schedule of the results enter the row construction. A nine-cell
packet suffices to restore the western field against any continuation.

An effective data site is one whose individual toggle would change
h at tick T+8. In a diagnostic copy toggle only the pulse at tick T+7.
On the entire following row exactly one site differs, the new control.
This change alters the set of effective sites among b, c and d
**for every possible assignment**. The data sites themselves are
unchanged. In every four consecutive rounds at least one of these
diagnostics suppresses a data read that was effective in the original.
On the original row at least one effective data read occurs in every
three rounds. These guarantees come from a seven-bit prefix check and
a decreasing integer in the range zero through three.

## Freshness and simultaneous records

Coordinates r below move right, naming site r+t at tick t. The ray
r = −9n−17 takes values 1010101 from T through T+6, independently
of the input. Its entire earlier history is also independent of the
input. The pulse then reaches it and the output is written there.
The destinations are distinct and nine rays apart. If the pulse is
changed, the two histories continue to differ at that ray on every
subsequent tick, even though the values can change.

A stronger diagnostic selects alternate pulses. For a binary word of
length N, toggle the pulse at tick 15+16i, site −2−2i when letter i is
one. All 2^N choices have distinct N-bit readings together on a single
row. At tick 8+16N+t, read the N sites 16N+t−9−18i, for any t ≥ 0.
Each pulse choice preserves the conditions needed by the next trial.
The all-zero choice is the ordinary evolution. These choices describe
separate experimental histories. The theorem proves distinguishability
of the entire edit history. It does not assert independent user data
in a single unmodified run.

## Verification

Import `Rule30.CompassBellCrestTempoFieldArchive` in namespace
`Rule30.HiddenTile.Difference.Pivot.Tempo.Field`.

| Theorem | Statement |
| --- | --- |
| `west`, `raw`, `ordinary` | Literal seed, packet and output at every round |
| `feedback`, `Run.dispatch` | Single-site pulse and changed next test |
| `recurring`, `veto` | Effective and suppressible data uses |
| `fresh`, `preload`, `retained` | Earlier equality, seven preloads and later difference |
| `Archive.ready`, `Archive.distinct` | Validity and injectivity of the pulse trials |

    python -m research compass_bell_crest_tempo_field --rounds 4000 --pulse 2025
    python -m research compass_bell_crest_tempo_field 0000001 --rounds 4000 --pulse 2
    python -m unittest discover -s tests -p test_compass_bell_crest_tempo_field.py

The first run has 2055 high controls, 3825 rounds with effective
data and 3344 with a suppressible read. The second has 2040, 3811
and 3307. The replay reconstructs the west by left permutivity,
checks raw pulses and writes, and uses separate orbits for the
requested diagnostic. The tests include every five-pulse edit word
on two common snapshots.
