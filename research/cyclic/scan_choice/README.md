# A leading zero changes the fate of a generated tape

The ordinary cyclic tag program `(0,10)` exhibits a phase-sensitive halt
on every input of the form `B a₀0 a₁0 ...`. Each of the letters B and aᵢ
can be chosen independently. On one fixed installation for each length,
the raw Rule 30 signals produce an early return, a later return or
permanent silence. One stationary detector at site −26 handles all lengths.

## Why phase matters

Write h for the number of true aᵢ. The first pass ends in phase 1.
Each true aᵢ contributes `10`. A true B adds a single zero in front.

* With B=0 the next pass replaces each `10` by `10` and returns to phase 1.
  The machine stops just when h=0.
* With B=1 the leading zero shifts every generated one to phase 0.
  The next pass makes exactly h zeros. Those zeros erase completely.

[ChoiceSource](../../../Rule30/CyclicScanChoiceSource.lean) proves these statements
for every length using the actual tag transition. In particular `010` runs
forever and `110` stops, even though both produce the same `10` block.

## One physical branch with two possible return times

Use the [scan with a live Meter](../scan_canal/README.md) on the m records
`(aᵢ,0)`. Its periodic exteriors, seams and geometry are independent of
the data. The western preparation also takes the first input bit B.
At s = 213 + 14297m a 30-cell panel stands immediately east of station
d = 41n, where n is the number of links. Its 14th cell contains B. The
eastern scan has put E = [h>0] at d+31 behind a low at d+30.

| B | E | First packet at d−41 after s | Queue at the station near 0 |
|---|---|---:|---|
| 0 | 0 | 201 | Drains on the later lap |
| 0 | 1 | never | Continues indefinitely |
| 1 | either | 175 | Drains one lap earlier |

For B=0 the existing Coupler uses the panel `0x1810d0c7` low bit first.
For B=1 the panel is `0x1810f0c7`. A [175-step certificate](../../../Rule30/CyclicScanChoicePath.lean)
checks the early response for **every** continuation starting at d+31.
Both branches then cross 41 cells per 129 ticks. The resulting release
command time is T = s + 72 + 129(n−1) + 117 − 26B, a multiple of 26.
A return changes the actual station commands to `1 → 10 → 0 → empty`
at T, T+19, T+26 and T+45. The first consecutive lows at −26 end at
T+73. Without a return the queue keeps cycling `1 → 11 → 1` forever.

[ChoiceReport](../../../Rule30/CyclicScanChoiceReport.lean) proves the all-tick
equivalence `correct`, exact dates `firstDate`, `earlier`, and the
positive and quiet queue laws `release`, `quiet`. The installed board uses
only the first bit, literal input records and their count. No tag-program
evaluation selects the return date. In the basic layout `sameRow` proves
that switching B gives **exactly one differing site on the entire reached
row at s**. The corresponding change to the initial western preparation
may involve many cells. The diagnostic `intervention` flips that one site
at s and proves the detector now follows the opposite source input.

## Writing and reading all generated letters

The basic layout stores each generated `10` block. The `--prefix` layout
adds a first record `(0,B)`, so m now counts one more record. This copy
of B does not change h. It supplies the optional one-letter slot. The
prefix layout has the same verdict and delay formulas. The whole-row
one-site comparison above applies to the basic layout.

In the prefix layout, put j = d+31−149. At tick 248 every pending slot
is present simultaneously. For a slot due at u, its three cells begin
at j−u+248. In increasing order, the third bit marks occupancy.

| Slot | Due u | Tick 0 at the same cells | Tick 248 |
|---|---|---|---|
| Leading zero | 221m+1421 | `100` | `000` or `001` |
| Block in record i, zero based | 221m+14076i+367 | `000` | `000` or `101` |

At u the triple has reached j. If occupied, the first letter is read at
j on tick u and a block's second letter at j on tick u+6. All read dates
are strictly ordered and lie between tick 248 and s. The reader stays at
one site through this entire scan. Its position varies with length, while
the final −26 alarm stays fixed.

[ChoiceCells](../../../Rule30/CyclicScanChoiceCells.lean) proves the old and new
cells and stationary arrivals. [ChoiceFifo](../../../Rule30/CyclicScanChoiceFifo.lean)
proves the block sequence. [ChoiceFull](../../../Rule30/CyclicScanChoiceFull.lean)
proves `Full.fifo`, `Full.readout`, `Full.correct` and `Full.firstDate`
on a single orbit of the prefix encoding. The ordered raw column reads
are exactly the complete tape reached by the tag program after one pass.

The detector uses the panel copy of B and the scan delay. The raw FIFO
reads witness the generated word. These proofs do not show that the
receiver consumes those reads to seed a second independent scan.
This input family has a simple halting criterion and establishes no
universality claim.

## Replay

```sh
lake build Rule30.CyclicScanChoiceFull
make hidden_tile_pin orbit_fast
python3 -m research cyclic_scan_choice 010
python3 -m research cyclic_scan_choice 010 --edit phase
python3 -m research cyclic_scan_choice 110 --prefix
python3 -m research cyclic_scan_choice --lean | cmp - Rule30/CyclicScanChoicePath.lean
python3 -B -m unittest discover -s tests -p test_cyclic_scan_choice.py
```

At m=1 the ordinary runs on `110`, `000` and `010` first report at
458635, 458661 and never, respectively. The prefix run on `110`
reads `010` and first reports at 905211. The replay checks both possible
packet windows, every detector tick through the later possible date,
and the actual queue commands. Infinite quiet is a Lean conclusion.
The optional `--edit phase` and `--edit data` change d+14 and d+31,
respectively, after the tick-s samples. No such edit is used ordinarily.
