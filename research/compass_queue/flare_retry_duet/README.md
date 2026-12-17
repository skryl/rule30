# Two marked commands report through one fixed word

Watch **1011000100000 at sites 292 through 304**, increasing site
order, on every Rule 30 tick. The same detector reports the first
trial and the generated trial independently. The row runs without
clock inputs or interventions. The table lists every occurrence,
including all occurrences after a first hit.

| Tape | Successful marked launches | All detector hits |
| --- | --- | --- |
| 00 | none | none |
| 01 | 790 | 2936 |
| 10 | 0 | 221 |
| 11 | 0 and 786 | 221 and 2936 |

Use [Retry](../flare_retry/README.md)'s cyclic appendants
`ε,1`, marking a one at slot 0. Write the input as ab. The first
command consumes a without appending anything. The second consumes
b and appends a one exactly when b is one. If this happens, slot 0
now reads a **generated** one. Thus 01 misses the first trial and
succeeds on its second. Counting both successes on 11 uses the
ordinary continuation of the cyclic command sequence after the
first mark. Eventual halting at the first mark follows as well.

## Six individual edits

In each separate diagnostic, change just the indicated cell on the
specified row and let ordinary Rule 30 continue. All detector dates
below count from installation. On both 11 runs with a generated
report removed, the early report is unchanged even when the edit
precedes that report.

| Tape | Role | Tick | Site | Bit before edit | All remaining hits |
| --- | --- | ---: | ---: | ---: | --- |
| 10 | First marked head | 0 | 74 | 1 | none |
| 11 | First marked head | 0 | 74 | 1 | 2936 |
| 01 | Writer | 6 | 69 | 1 | none |
| 11 | Writer | 2 | 68 | 0 | 221 |
| 01 | Generated marked head | 790 | 846 | 0 | none |
| 11 | Generated marked head | 786 | 846 | 0 | 221 |

Every edited cell is the actual tap of a high source head at its
launch. Physical polarity depends on the clock. Changing that cell
rules out every high-head parse at that instant, at any address.
A diagnostic may no longer encode a source execution. In the case
of 11 with its first cell changed the entire row is the ordinary 01
installation.

## Direct finite installation

Use the [137-cell steering plate](../../quick_library/steer/README.md) to the
west of zero. At negative i take bit i mod 137 of
`0x616731d99ced277392fc8e7f03e9c0c217`. Sites 0 through 78 are the
following integers in low-bit-first order. All higher sites are zero.

| Sites | Integer |
| --- | --- |
| 0–31 | `0xaa9c7f2a` |
| 32–41 | 224 |
| 42–78 | Retry fuel below |

~~~python
z = 0x1e5f68ec78 ^ (a << 32) ^ ((1-b) << (24 if a else 21))
~~~

The steering prefix and the ten-cell spacer are common to every
tape. The input cells are literal. Site 74 holds a. Site 63 holds
b when a is zero, site 66 holds b when a is one. Changing b flips
exactly one cell. The positions are the actual first and second
taps on the moving Queue with period 2 and header site 77. Reading
the program and advancing according to that clock is an external
description of the same physical run. The stationary word detector
only examines its thirteen cells. No inverse strip, preparation
depending on a future answer, or run-time querying is used by the
detector.

## How the fixed window closes

The steering marker advances one site every eleven ticks,
independently of the entire suffix above 31. At time 11k+r with
0 ≤ r < 11 the western field is known up to the marker and part
of the register. This determines site −11 on every tick. The
verified scan from tick 0 through 3464 packs **all** cells from
−10 onward, updates them with the known left neighbor, and
compares the same thirteen positions on each tick. For an edit
the scan changes the corresponding bit and continues from the
edited row. The light cone below each edit preserves the marker
through its next complete return. At every tick from 3465 on, the
detector lies wholly on the plate. All 137 plate phases exclude
the word. The steering front supplies a physical cutoff.

A second stationary local predicate on this same row detects the
**first** marked launch at its exact source time. Require ones at
18, 68, 74 and zeros at 15, 17, 21, 28, 35, 58, 844, 845, 846.
This sparse predicate spans 832 sites. The nine lower conditions
can hold only at 0 and 790, for every upper continuation of the
steering marker. The three consecutive eastern cells test the
generated head neighborhood. On 11 only the initial launch
qualifies for this sparse predicate. The contiguous word above
reports both visits independently.

The table, spacer and detector were selected by finite search.
The proof covers exactly this two-bit family, and also excludes
any hit on the empty encoding. It gives two opportunities, with
bounded observation times. It does not give an indefinitely
recurring receiver or general cyclic tag halting.

## Verification

Import `Rule30.CompassQueueFlareRetryTrace`. The main namespace
is `Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet`.

* `exact`, `both`, `reports`, `past` and `distinct` give the complete
  detector history, one report per successful raw Queue command
  after its launch.
* `initialSite`, `writerSiteIs` and `childSite` identify the real
  taps and prove parse exclusion. `removeFirst`, `removeWriter`
  and `removeChild` give the six complete edited histories.
* `unique` separates all ordinary snapshots across inputs and
  elapsed times. `simulation`, `initialized`, `single` and
  `correct` give a single-valued simulation through the first
  mark with positive command durations. `noInput` covers the empty
  encoding.
* In the parent namespace `Anchor`, `only`, `openAt`, `exact`,
  `qualify`, `veto` and `retryHit` cover the sparse predicate.
  `moves` verifies the external Queue transitions on the same row.

~~~sh
lake build Rule30.CompassQueueFlareRetryTrace
python -m research compass_queue_flare_retry_duet
python -m unittest discover -s tests -p 'test_compass_queue_flare_retry_duet.py'
~~~

The Python replay uses an independent exact light cone through one
full additional plate period. Lean proves permanent exclusion.
