# A running count sets the time of a stationary pulse

The [Braid reader](../braid/README.md) uses its address to pick one of two
bits. The chosen bit becomes the next address. In this version that same
bit changes the time needed to reach the next record.

Take any length `n`, any initial address and any threshold `0 ≤ c ≤ n`.
Let `h` count the high choices, excluding the initial address. Monitor the
ten cells 0 through 9 every tick for `0011110100`, in increasing site order.

* If `h ≥ c`, the first occurrence is at tick `3648n + 419 + 180c − 240h`.
* If `h < c`, the word never occurs there.

The detector is always armed. All rows of a given length and threshold
differ only at one site per operand and one for the initial address.
[Lean proves the two directions and the first time](../../../Rule30/QuickLibraryPace.lean)
for finite patches between fixed alternating and blank tails.

## Three runs

```sh
make orbit_fast
python3 -m research quick_library_pace 0 1 10 01
python3 -m research quick_library_pace 0 1 10 10
python3 -m research quick_library_pace 1 1 10 01
```

Each command gives the starting address, threshold and two records. The
left digit of each record is selected at address zero.

| Start | Records | Selected bits | First hit |
|---|---|---|---|
| 0 | 10 01 | 1 1 | 7,415 |
| 0 | 10 10 | 1 0 | 7,655 |
| 1 | 10 01 | 0 0 | Never |

The first and third rows differ at just the launch site. The first
choice changes which operand is read in the second record.

## Why one high bit saves 240 ticks

A tile waiting for the reader moves one site east per tick and has a
twelve-tick internal cycle. The table gives widths in these moving
coordinates. Physical travel west is width minus ticks.

| Tile | Width | Ticks | Travel west |
|---|---:|---:|---:|
| Read an operand pair | 274 | 192 | 82 |
| Preserve a low address | 198 | 144 | 54 |
| Preserve a high address | 198 | 132 | 66 |
| Merge either address into a pulse | 116 | 84 | 32 |
| One step of the final track | 48 | 36 | 12 |

The two delay rows use exactly the same 198 bits. Five delays follow
each operand pair, so an extra high bit saves sixty ticks and sends the
reader sixty sites farther west. On the final track this saves five
more steps of 36 ticks each.

After an eleven-tick launch, all records and the merge, the pulse
enters the track at tick `95 + 912n − 60h`. Its site is `12k`, where
`k = 76n + 9 + 5(c − h)`. There are `N = 76n + 10` track tiles.
For `h ≥ c` the pulse reaches site zero with at least one tile left.
For `h < c` even after all N steps its site is at least 48.

## Why the detector can stay on

[Quiet track](../../../Rule30/QuickLibraryPaceQuiet.lean) excludes the marker at
all 48 offsets in every phase, even across tile boundaries.
[The approach](../../../Rule30/QuickLibraryPaceNear.lean) checks every intermediate
tick when the pulse begins a step 12, 24, 36 or 48 sites from zero.
It checks all possible bits entering the known region.
[The induction](../../../Rule30/QuickLibraryPaceRun.lean) combines those checks
over any number of steps.

The track begins at site `13 + 60c` and extends west to
`B = 13 + 60c − 48N`. Its lower edge supplies the same clock through
tick `−B` on every rejected run. The fixed western patch is an inverse
image of an alternating half-line through site zero under that clock.
At tick `1 − B` the half-line has a one at site zero. Rule 30 keeps
it that way forever, independently of all remaining cells on the east.
The marker starts with zero. This proves permanent silence, including
after the track ceases to be quiet. See [the encoder](../../../Rule30/QuickLibraryPaceSeed.lean)
and [the detector proof](../../../Rule30/QuickLibraryPaceAlarm.lean).

## How much history affects the result?

Encode an input zero by `01` and an input one by `10`. Starting from
address zero, each address is the parity of the prefix just processed.
The detector can test whether a strict majority of prefixes have odd
parity.

Even an observer told the length in advance needs an unbounded number
of intermediate states to do this in one pass. For length `2n + 2`,
choose first halves whose running parities are `i` ones followed by
`n + 1 − i` zeros, for `0 ≤ i ≤ n`. Every such half ends at address
zero. A common second half with `n + 1 − j` ones followed by `j` zeros
in its parity sequence makes the detector fire exactly when `i > j`.
Thus the first half has at least `n + 1` distinguishable outcomes.
[The lower bound](../../../Rule30/QuickLibraryPaceLanguage.lean) allows the
summary and decision functions to depend on n.

The physical count is carried by the position and timing of a single
scan. The time bound still depends on the input length, and the western
patch is prepared for that length and threshold. This leaves open a
test of an arbitrary late halting event and a way to reuse the count
in an unbounded computation.

## Verification

```sh
lake build Rule30.QuickLibraryPaceLanguage
python3 -m unittest discover -s tests -p test_quick_library_pace.py
```

The [tests](../../../tests/python/quick_library/test_quick_library_pace.py) exhaust tapes through
two records, both starting addresses and every allowed threshold.
They compare raw stationary windows on representative complete patches.
The numerical observation ends after a finite interval. Permanent
silence follows from the invariant above.
