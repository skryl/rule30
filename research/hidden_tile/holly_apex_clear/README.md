# Two physically erased halt attempts, then a successful retry

The [Apex counter](../holly_apex_retry/README.md) can recover from
a specific one-cell fault even with **every transmission gate open**.
At tick 541,271 of any 541,678-tick visit, force site **+175** low.
That prevents a pending alarm from firing on the next visit. All
fifteen other register outputs and the entire western continuation
survive unchanged. No condition on the input or command selects
whether to clear the site.

This is a controlled fault test. In the ordinary Rule 30 orbit the
alarm is sent immediately and then repeatedly. The comparison run
uses the same initial row and the same enabled gates, with external
edits at the selected dates. The proof applies to this particular
location, time and direction of error.

## What changes

In the fixed decrement, increment loop, input value zero runs out
of data after thirteen cyclic tag steps. Value four survives forever.
The following [AVX512 replay](hidden_tile_holly_apex_clear.py) starts
with the last pop of the decrement. The first two generated bits
at +175 are high on **both inputs**, so each clear changes exactly
one cell even on the healthy run.

| Input | Forced clears | Raw labels at steps 12, 13, 14, 15 | Highs at −884 |
| ---: | ---: | --- | --- |
| 0 | 0 | 0, 15, 15, 15 | 0111 |
| 0 | 2 | 0, 13, 13, 15 | 0001 |
| 4 | 0 | 4, 3, 2, 1 | 0000 |
| 4 | 2 | 4, 3, 2, 1 | 0000 |

The clear dates measured from step 12 are 541,271 and 1,082,949.
Label 13 physically holds the empty state while suppressing the
next 0110 flag. Label 15 sends that flag at sites −613 through
−610 at offset 662. Both feed the same next transition. No
additional input or reset is needed for the next attempt.

## The guarantee

* [Clear.selected](../../../Rule30/HiddenTileHollyApexClear.lean) applies
  to **any** full Bridge table. At 443 ticks before return, the
  sixteen results are in Four shells at site 170. The
  [landing proof](../../../Rule30/HiddenTileHollyApexClearLand.lean) splits
  the last 443 ticks into 36 and 407. At the split the selected
  site is high on six branches. Clearing it changes only the return
  from phase 5 to phase 3. [The certificates](../../../Rule30/HiddenTileHollyApexClearCode.lean)
  include arbitrary material east of each incoming shell.
* [Clear.rolling](../../../Rule30/HiddenTileHollyApexClearAlarm.lean) covers
  every ordinary tick of the interrupted trajectory, including
  detector windows crossing edits. In the 407 ticks left after
  each edit no signal can cross the 1,059 sites to the sensor.
  The next launch either emits or keeps the request pending.
* [Clear.common](../../../Rule30/HiddenTileHollyApexClearResult.lean)
  chooses common periodic exteriors for the script before any
  choice of input or fault schedule. Even infinitely many clears
  are allowed if infinitely many enabled attempts survive. A
  detector hit exists beyond every cutoff exactly when the source
  ever empties. Queue decoding remains correct even under permanent
  suppression.
* For any n consecutive lost attempts starting with the first,
  `firstSuccess` places the first match at
  **541678 × (13+n) + 2109**. The last detector sample comes
  147,043 ticks later. Every healthy starting value from one
  through eleven stays silent under any such schedule.

This remains a bounded unary counter. The proof leaves open how a
different, unbounded machine can generate the trigger and how to
survive other disturbances in a transmission path.

```sh
lake build Rule30.HiddenTileHollyApexClearResult
make orbit_fast preload_fast
python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_clear.py'
python -m research hidden_tile_holly_apex_clear
```

The short tests regenerate all numerical proof paths and run each
landing on three eastern backgrounds. The larger replay runs one
exact light cone per row of the table. It samples every returned
shell, all 400 cells of each launch, both fault sites before editing
and all 493 detector samples at each scheduled start.
