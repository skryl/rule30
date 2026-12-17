# A third dependent emission on the Horn port

[Refeed](../scan_horn_refeed/README.md) brings a generated `a000` back to
the head. If a is high, that head appends `0100`. Here its second bit
causes another physical write at the same site +7. This contact is
available again at every other visit forever. The four rules remain
`(0100, 1000, 0000, 0010)`.

Fix p,q ≥ 0 and let L = 2(p+q)+5. At visit j = L+2r, r ≥ 0, a surviving
queue reads `0100`. The two deletions through its high bit leave
`00 1000`. The two leading zeros drain in the next two deletions. The
surviving `1000` then produces the next `0100`.

## Contact and readback

The [ten protected sites](../../../Rule30/CyclicScanHornEncorePin.lean) from
0 to 9 contain `1100000001` when present and `1100000101` when absent.
Thus site +7 is **active low** at this third contact. The first two
contacts in Refeed are active high. The third contact occurs at
49,148 j + 24,574. One tick later sites +8,+3,+4,+5 show `1000` when
present. The vacant reading is `0000`, with the separate high bit on
+7 at contact indicating that no word is queued.

At a live contact, flipping just +7 removes the newly generated
`1000` and preserves the two residual zeros. [The source and physical
readback theorem](../../../Rule30/CyclicScanHornEncoreWrite.lean) proves that
the next visit sees the edited appendant, using a separate occupancy
test. Setting a vacant contact to present instead injects a new word
into the empty register. This is an explicit diagnostic restart of a
halted source.

With no edits, [unedited](../../../Rule30/CyclicScanHornEncoreEntry.lean)
gives literal Rule 30 at every tick. The [same contact returns](../../../Rule30/CyclicScanHornEncoreReturn.lean)
on the same sites after any positive number of two-visit cycles.
The [fixed horizontal and vertical detectors](../../../Rule30/CyclicScanHornEncoreTrace.lean)
report emptiness at exactly 49,148 i + 952 for each empty visit i.
Their proof includes every intervening tick and all windows crossing
a change.

## Raw replay

At p=1, q=0, r=1 the three possible assignment dates are 110583,
208879 and 466906. The replay checked 594,824 consecutive sensor
samples per row on an eastern period of 01011. In the table, a is the
source bit and u,v,w are the three assigned values. A single input bit
means u=v=w=a. A value matching the current site causes no edit.

| Input | Actual +7 changes | Heads at visits 7 through 12 | Alarm visits |
|:---|:---|:---|:---|
| 1 | none | 0100, 1000, 0100, 1000, 0100, 1000 | none |
| 1010 | first, second, third | 0100, 1000, 0100, ε, ε, ε | 10, 11, 12 |
| 1101 | second, third | ε, ε, ε, 1000, 0100, 1000 | 7, 8, 9 |
| 0 | none | ε, ε, ε, ε, ε, ε | 7 through 12 |

The contact stores one surviving binary choice. The earlier delay
lengths still enter the common western program. Independent storage
of an arbitrary nonuniform sequence of pending words remains open.

```sh
make orbit_fast preload_fast
python3 -B -m research cyclic_scan_horn_encore 1 0 1 1010 --cycles 3
python3 -B -m unittest discover -s tests -p test_cyclic_scan_horn_encore.py
lake build Rule30.CyclicScanHornEncoreWrite
```
