# A one-cell launch after the FIFO scan

For [the (11, 00) scan](../scan/README.md), let m be the number of input
pairs, rounding up. At tick **D = 204 + 14297m**, site **149** holds
one exactly when the cyclic tag source eventually empties. The
ordinary run uses the original encoding and no edits.

| Site 149 at D | First spatial match at −12 through 0 | First 0001000 starting at site −13 |
| --- | --- | --- |
| 1 | D + 1020 | D + 1062 |
| 0 | Never | Never |
| 0 changed to 1 at D in a separate trial | D + 1020 | D + 1062 |

The spatial pattern is 0010101101010. Each alarm is checked
on every tick. The temporal test finishes six ticks after the
listed start. It can match more than once. The diagnostic changes
one site once, after both reads of every occupied slot. All other
cells at D and the entire earlier history are retained.

## Why the change works

Every high letter equal to one adds 170 ticks to the pulse's travel.
D is 136 ticks past the earliest possible terminal entry. In the
earliest case the pulse has crossed two more middle pieces and
presents its marker at sites 138 through 150. The bit at offset 11
is one.

Otherwise the terminal material is still undisturbed. A block of
1404 sites from −1110 through 293 has a fixed phase. Its eastern
234 sites are nine periods of the background. Changing bit 89 of
that block's eastern 234 sites makes exactly the
[HiddenTile header](../../../Rule30/HiddenTile.lean). The remaining 1170
sites provide the entire runway for the new pulse. The launch
proof allows arbitrary exterior material. Contact time depends on
length alone and is used only to identify this bit and to time the
diagnostic. Neither alarm is gated by it.

[verdict and Idle.trigger](../../../Rule30/CyclicScanOverride.lean) prove the
bit and the new launch. [Start.first](../../../Rule30/CyclicScanOverrideRun.lean)
and [Start.earliest](../../../Rule30/CyclicScanColumnDate.lean) give the
relative first dates. [Column.past](../../../Rule30/CyclicScanColumnFirst.lean)
excludes earlier vertical matches on the moving front.
[Column.firstDate](../../../Rule30/CyclicScanColumnDate.lean) gives the
ordinary first date for every input, including empty.
[data and forced](../../../Rule30/CyclicScanContact.lean) state the semantic
bit and absolute first dates on the spliced diagnostic trace,
including tests that straddle D.

This is a one-way launch on the quiet branch. It does not show
that clearing a marker suppresses a pulse already under way. The
diagnostic is separate from the ordinary source simulation. The
construction still uses the decidable program (11, 00) and has no
unbounded recycling of generated records.

## Replay

```sh
make hidden_tile_pin orbit_fast
python3 -m research cyclic_scan_contact 011
python3 -m research cyclic_scan_contact 0101
python3 -m unittest discover -s tests -p test_cyclic_scan_contact.py -v
lake build Rule30.CyclicScanContact
```

For **011**, site 149 is zero at tick 28798. The ordinary alarms
stay silent. The single edit yields a spatial hit at 29818 and a
vertical match starting at 29860. For **0101** the ordinary orbit
itself has those first dates. The [replay](cyclic_scan_contact.py)
checks finite windows on actual Rule 30 light cones. Permanent
silence and the universal dates are Lean results.
