# Two fixed alarms for every input of one three-phase table

[Direct certificate](../../../Rule30/CompassBellCrestRibbonImmediate.lean) ·
[Four-site certificate](../../../Rule30/CompassBellCrestRibbon.lean) ·
[Independent replay](compass_bell_crest_ribbon.py)

Start the cyclic tag table **(1, 1, 01)** in phase 0 on any finite
binary word. A one read at phase 1 is the event of interest. Source
exhaustion stays silent. The same effective encoding works for every
input, including the empty word.

* Watch `11101` at sites 13 through 17. At the first marked command
  these five adjacent sites give an immediate report.
* Alternatively watch `0011` at sites −2 through 1. Its first report
  is exactly 29 ticks later.

Both detectors watch every ordinary tick starting at zero. Neither
uses a clock, a moving address or an external launch signal. Either
detector alone suffices. If there is no marked command neither word
ever appears at its respective location.

This table has a finite-state description of its behavior up to a
mark. The encoder exploits this fact. No universal program, unbounded
work tape or general local halt reduction follows from this result.

## The physical comparison

[Ribbon.now](../../../Rule30/CompassBellCrestRibbonImmediate.lean) relates the
full source configuration at command j to the physical row at tick

```
286 floor(j/3) + 11 (j mod 3).
```

This passive comparison starts at zero. Its gaps repeat 11, 11, 264.
The relation is single-valued. The immediate detector agrees with the
marked predicate on the very same row. Its word is absent at every
earlier ordinary tick, including all ticks between comparisons.

At any live command `3k+1`, including the first mark,
[site 17](../../../Rule30/CompassBellCrestRibbonInput.lean) is exactly the
source head, with exhaustion read as zero. Sites 13 through 16 are
`1110`. The contact is at `11+286k`. Eleven ticks later site 12
is the complement of that head, having been high one tick earlier.
The four-site alarm follows at `40+286k` on the first marked branch.
[Ribbon.sim](../../../Rule30/CompassBellCrestRibbonSimulation.lean) gives a
second simulation with gaps 22, 22, 242 for this later contact.

| Input | First marked command | First 11101 | First 0011 |
|---|---:|---:|---:|
| empty | none | never | never |
| `0101` | 1 | 11 | 40 |
| `0011` | none | never | never |
| `10` | 4 | 297 | 326 |
| `0011011011010` | 25 | 2,299 | 2,328 |
| `0011011011011` | none | never | never |

The two four-bit inputs had identical boards in
[the direct-copy family](../crest_relay/README.md). This encoding
separates them. For every n ≥ 1 the family there gives first marks
`3(n+i)+1` for each `0 ≤ i ≤ n` and a productive silent cycle, all
at length 3n+1. Input `10` first produces one, which then produces
`01`. The mark reads the one of this second generation.

## What the encoder computes

[Ribbon.layout](../../../Rule30/CompassBellCrestRibbonSource.lean) uses two
passes over the supplied tape. No invocation of the source step,
search for a mark, trace inversion or selection of a launch time
occurs in the encoder. It does encode the types of potential
**first-generation appendants** and uses their parity for alignment.

1. For every symbol y at an input index congruent to 1 modulo 3,
   write the pair `(y, 1)`.
2. In input order, retain a token A for every one at an index
   congruent to 0, and a token B for every one at an index congruent
   to 2. All other symbols contribute no token. Encode A as 1 and
   B as 0. The corresponding appendants are `1` and `01`.
3. Apply the edge adjustment below, then append A if the resulting
   number of tokens is odd. Take successive pairs of tokens and
   write their two bits in reversed order after the direct pairs.

| Input length modulo 3 | Adjustment to token sequence E |
|---:|---|
| 0 | Leave E unchanged |
| 1 | Use A E B |
| 2 | Empty stays empty. Replace A F by F B and B F by A F |

Every physical pair has ordinary values `(0, 1)`. The prefix of
direct pairs covers the initially supplied phase-one positions.
In the absence of an earlier mark, a complete initial triple
`x0z` writes A when x is one and B when z is one.
[RibbonTail](../../../Rule30/CompassBellCrestRibbonTail.lean) checks all
incomplete endings including exhaustion. For generated tokens
starting at phase 0, A B gives `101`. Reading that triple returns
`101` to the back without a mark. A A and B followed by either
token give a one at phase 1. A final unpaired token also leads to
a one at phase 1, possibly from the following generation.
[RibbonPairs](../../../Rule30/CompassBellCrestRibbonPairs.lean) proves these
claims even with arbitrarily many returned triples behind the tokens.

## Rule 30 installation

For input length m put `n = m+2`, `A(i) = 9+143i`,
`g = 123+286n` and `r = 1443+1606n`.
[Ribbon.code](../../../Rule30/CompassBellCrestRibbonMount.lean) uses a patch
of length `4647+1606m` starting at 9. The left period is 143 and
the right side is blank. Below g the Flare background at site j
has index `47+(j−9)`. Place pair i at `A(i)+12` and `A(i)+13`.
At g place the eight low-first bits of 176. Copy the raw input at
g+8, then put zeros except for one isolated one at r.

Every pair is tested by the same four-case Rule 30 cone. The first
discrepancy sends a signal, or the terminal shield stays intact
forever. The copy of the input and isolated marker beyond the cap
serve only to prove [state uniqueness](../../../Rule30/CompassBellCrestRibbonUnique.lean).
This argument can use the whole row, including the absolute location
of its last one. It gives no bounded local decoder for the complete
tape. The two alarm proofs are independent of the suffix past the cap.

[Early.timing](../../../Rule30/CompassBellCrestEarlyRun.lean) works for the
more general recurrent eight-cell Flare port with arbitrary higher
cells. During each successful wait a finite mask excludes `11101`
on all eleven ordinary ticks. A request puts packed word 376 in the
nine-cell entrance. Its last five bits read `11101`. The proof for
the installed rows also tracks the moving front before arrival. This
excludes the generic port's other matched pair at live comparisons.

## Independent interventions

[Wire17](../../../Rule30/CompassBellCrestRibbonWire.lean) fixes only site 17
in a separate evolution from a live phase-one comparison. A high gives
an immediate trigger and first lower alarm at relative tick 29. A low
prevents the adjacent trigger through tick 10 and the lower alarm
through tick 39. This is a finite suppression guarantee. On input
`0011011011010` flipping site 17 low at 2,299 gives a new trigger at
2,387 and a lower alarm at 2,416 in the replay. The independent
site-12 change at 2,310 instead gives a lower alarm at 2,339.

```sh
lake build Rule30.CompassBellCrestRibbonWire
python -m research compass_bell_crest_ribbon 10 --diagnostic
python -m research compass_bell_crest_ribbon --diagnostic --all 4
python -m research compass_bell_crest_ribbon --layout 17
python -m unittest discover -s tests -p test_compass_bell_crest_ribbon.py
```

The replay reads the ordinary orbit first and separately compares
the full prefix with direct cyclic tag execution. Use `--backend python`
for the integer implementation or build `orbit_fast` for the native
implementation. The layout-only comparison does no Rule 30 evolution.
Finite replays check examples. The implications for arbitrary words
and infinite silent runs use the Lean proofs.
