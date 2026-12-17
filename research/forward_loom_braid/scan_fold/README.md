# A complete two-sided Rule 110 update

[Scan from the middle out](https://rule30.computer/#circuits?demo=growth&mode=fold110&t=686) · [Simulation checklist](https://rule30.computer/#proof?route=simulation)

For any Rule 110 row, **one unedited Rule 30 orbit emits the next
value of every cell**, from the center outward. Each value is a
single physical cell. Read one every 45 ticks, moving 27 sites west.

This is one generation, spread over time. The answers need never
coexist on a horizontal Rule 30 row. There is no finite tick at which
an infinite row has finished. Recovering the answer cells for another
sweep would require new machinery.

A separate [two-generation circuit](../duplex_fold/README.md)
now handles the first two updates of every cell. Both designs are
specialized to fixed depth.

## Which cells are covered?

| Target | What the construction proves |
| --- | --- |
| Any finite interval | The [direct scan](../scan/README.md) emits one answer every 15 ticks. A patch of 24N+7 cells suffices for N answers with arbitrary Rule 30 exteriors. |
| A half-line | The same scan continues indefinitely if supplied with an infinite encoded input. |
| Every integer position | The folded scan below includes both ends on a single orbit, using one of every three emissions. |

## Input layout

Label the input by integers and call it v. At each position j, copy
the three original bits v[j−1], v[j], v[j+1]. Arrange the copies
according to the table. The encoder never evaluates the Rule 110 rule.

| Output index s | Target position j | Input indices copied | Rule 30 tick | Rule 30 site |
| ---: | ---: | --- | ---: | ---: |
| 0 | 0 | −1, 0, 1 | 11 | −1 |
| 1 | −1 | −2, −1, 0 | 56 | −28 |
| 2 | 1 | 0, 1, 2 | 101 | −55 |
| 3 | −2 | −3, −2, −1 | 146 | −82 |
| 4 | 2 | 1, 2, 3 | 191 | −109 |
| 5 | −3 | −4, −3, −2 | 236 | −136 |

The direct scanner handles all overlapping triples, including those
that straddle a boundary between copies. Only every third triple is
needed. Its index is 3s. Substituting this into the scanner coordinates
gives tick 45s+11 and site −27s−1. The schedule is the same for every
input. The [Lean proof](../../../Rule30/ForwardLoomBraidScanFold.lean) verifies
the address formulas, their inverse, the physical outputs and a finite
version covering all sites from −n to n−1.

For inputs with periodic ends, take p to be a common positive
period. Beyond the finite middle, every 6p copied bits the right
neighborhood advances by p and the left neighborhood retreats by p.
The [exterior proof](../../../Rule30/ForwardLoomBraidScanFoldTail.lean) gives
a periodic western Rule 30 tail and a blank eastern tail for the
entire update. The western period can depend on the input. Arbitrary
nonperiodic source rows can require infinite nonperiodic encodings.

## Try a finite replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research forward_loom_braid_scan_fold 1001110100110101
python3 -m research forward_loom_braid_scan_fold 1011 --wrap
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_scan*.py'
lake build Rule30.ForwardLoomBraidScanFoldTail
```

With zero neighbors beyond the word, the first example updates sites
−8 through 7 from `1001110100110101` to `1011011101111111`. The table
reports the tick and Rule 30 site for each of the sixteen answers.
The second example wraps the **source** word, giving `1011 → 1110`.
Rule 30 itself still evolves on the line. The replay checks the
ordinary light cones and compares with the Rule 110 table afterwards.

## What feedback would have to do

One [Feed command](../../../Rule30/ForwardLoomBraidScanCount.lean) stores an
answer and makes it an input to a later Rule 110 gate. For an iterated
simulation each new triple must contain the three neighboring
answers from the last generation, or equivalent information.
Copying the printed replay back into a fresh run would leave that
job to the external reader. Rule 30 universality is open.
