# A pulse divider that writes a two-bit sum

The Restart controller emits a count `i` as a train of 15-tick pulses.
An 89-cell receiver exchanges two internal states on every pulse.
It reports the current parity when the train ends. At its first two
downstream cells, full pulses add one modulo four and a generated
remainder controls a final carry. The outgoing signal contains exactly
`floor(i/2)` complete 30-tick words before the remainder marker.

## A common observation time

For any positive `k`, take the controller script `1?+` followed by
`2k−1` copies of `1`. A single initial bit `a` at site −2 selects
`i = 2k+a`. Every other initial site is the same for either choice.
Write `b,c` for the two bits installed on the receiving end after the
fixed initialization. Their initial physical encoding occupies the
westernmost two cells.

The row is blank outside `[−N−90,0]`, where `N = 2562+1426k`. Ray
`j` means ordinary site `t−N−j` at absolute time `t`. Set
`D = 1774+990k` and `T = 1834+1020k`. These dates do not depend on
any of the three bits. Each entry below is one cell in one unedited
Rule 30 evolution.

| Tick | Ray | Value |
|---|---:|---|
| D + 60 | 89 | b |
| D + 60 | 90 | c |
| T | 89 | b |
| T | 90 | d = c XOR (k mod 2) |
| T + 1 | 87 | a |
| T + 1 | 88 | 0 |
| T + 3 | 89 | b XOR a |
| T + 3 | 90 | NOT(d XOR (a AND b)) |

Reading ray 89 as the low digit and ray 90 as the high digit gives
`(b + 2c + i + 2) mod 4` at `T + 3`. The two extra units come from
the terminal operation. For example, with `k=2,b=1,c=0`, both branches
start their final operation with 1. One branch adds 2 and gives 3.
The other adds 3 and gives 0. The carry changes the high digit too.

## The same rays carry the next train

A trit at cut `j` describes rays `j−1,j−2` in that order. Read
`00` as 0, `01` as 1 and either `1?` as 2. These determine all influence
on the western continuation for one tick. The following strings run
forward in time.

At tick D the receiver occupies rays 0 through 88, with ray 0 as
the least significant bit. The two states are

```text
16a052d680a6c5873503117
16ad73c4e8cf33873503117
```

Each incoming `212012121212020` exchanges these states. At cut 89
both states emit the same word `U = 212002122121212`. Termination
emits four further copies of U and then `2012201220` for even i
or `220201220` for odd i, starting in state zero. The first 60 ticks
are absorbed into the fixed preparation, leaving exactly i copies
followed by the marker. For general programs, either starting state
works and an initial one complements the marker choice.

Every U toggles ray 89. The same ray also determines the trits at
cut 90. Thus from D + 60 onward the next cut emits k copies of the
word in column two, then the indicated terminal prefix.

| b | Repeated word | a = 0 | a = 1 |
|---|---|---|---|
| 0 | `121222021212121202001212020202` | `1221200212` | `121222021212121212200212` |
| 1 | `202001212020202121222021212121` | `2002122120` | `202001212020202120122120` |

The two terminal prefixes are different for each b. No later cells
are specified by this table. The next cut may carry an arbitrary
prepared continuation. The first cell of that continuation is ray
90, already used for the high digit of the sum.

## Verification and limits

Run the replay and tests from the repository root.

```sh
python -m research.track.spool.spindle_portal_shade --pairs 2
python -m unittest tests.python.track.test_track_spool_spindle_portal_shade
```

The replay uses the packed orbit runner with automatic SIMD selection.
It samples every receiver state at pulse boundaries, both trit streams
and the output sites. The tests compare all eight inputs for each of
k = 1, 2, 3, 10. In those tests b and c are independently editable as
single initial cells. The general theorem permits joint encoding of
those two bits and proves a single independent literal for a.

The Lean files are `Rule30/TrackSpoolSpindlePortalShade*.lean`.
`issue` and `forward` describe the internal state and 15-tick train.
`quotient` advances to the 30-tick cut with the rest of the tape
free. `view` gives the physical operand, control and result cells.
`observed` covers arbitrary valid Restart scripts, where the reading
time can depend on the quotient. `runPair` and `written` give the
fixed sites, times and modular sum for the paired family above.

The paired row size and simulated time grow linearly in k. Preparing
the inverse histories with the supplied compiler uses at most
quadratic bit work. The quotient has a new clock. This division does
not restore the original 15-tick input interface. Another division
requires a different receiving word or a conversion. The construction
has no stationary halt alarm and proves no universality claim.
