# Shore

Shore pairs a fixed marked binary cyclic tag system with the stationary
word `001` at sites 1 through 3 of ordinary Rule 30. The alarm is armed
at every tick. Its nonregular input language already contains an exact
comparison between two independently placed fronts.

**Direction matters.** This cyclic tag system implements a scanner
for Rule 30. The scanner can be started on a raw binary tape, and one
fixed encoding maps that tape back to an entire physical row. We obtain
an exact correspondence on a family of tapes, including at every later
epoch. The scanner has a decidable alarm language on these tapes.
The result does not compile arbitrary cyclic tag programs into Rule 30.

**Finite bound.** [ShoreBound](../../../Rule30/CompassBellApertureSevenShoreBound.lean) applies `Plan.Pinned` to the whole
decoder. For any raw input with decoded offset `d`, site 2 stays
high from tick `9*((d+d%2)/2+2)` on. Only earlier ticks can report.
This also bounds physical search for marks on every prepared scanner
input, including cases outside the comparison family. The detector
language is decidable and nonregular. This alternating western
exterior rules out a halting reduction for an undecidable source.

## Two fronts

The left tail is a checkerboard, with ones on even sites through
`-2n`. Following a blank gap, the first one to the east is at `2m+3`.
All sites beyond that one may be arbitrary. The left edge advances
two cells every two ticks until the gap becomes too narrow. Its
fixed checkerboard prefix locks into place. The right edge travels
one cell west each tick.

* For `m ≤ n` the first hit is exactly at time `2m`. Every earlier tick
  has the three sites `000`.
* For `n < m` the checkerboard reaches site 0 by time `2n`. One tick
  later site 1 is high, then site 2 stays high forever. The detector
  remains silent for all time.

These are theorems `Set.first` and `Set.safe` in `ShoreRace`. The
particular row `pair n m` has only blanks east of the marker.

## One scanner for a wider class

A window starts at `-d`, agrees with the checkerboard through that
site, and contains at least `d+6` sites. Its last two sites and
everything to the east are blank. The initial binary tape encodes
the Well clock, a separator, the window and an end token. A clock
parameter `k` with `2^k` at least the window length suffices. The
scanner has 260000 phases. Its time tag is fixed at 28.

Each data digit carries one bit and a tag. The tags form a solid
prefix ending at site 2. From raw ones at their binary positions
modulo the program size, `read` recovers the digits.
`code` counts tags to locate the window and copies the bits,
adding at most one pad bit to align the western checkerboard.
This operation uses no evolution of either machine.

During a scan the two lags and current digit supply the Rule 30
neighborhood. The new data begin one site farther west. The first
two updates supply the correct checkerboard neighbors and the
last two new cells are blank. When sites 1 and 2 are both blank,
the boundary update sends a ticket bearing site 3. Its phase
is 0 or 1, and the appendant writes the new tagged site 2, which
equals the ticket bit. Only a one head at phase 1 is marked.

`Ready.restart` proves all of the following for any prepared binary tape.

* Each epoch starts in phase zero. The same decoder recovers the entire
  physical row on every new tape, including after previous marks.
* At a query the ticket is a fresh one head after consumption of
  the entire epoch's starting tape. Its phase equals the sampled bit.
* All binary marks, including those inside the scans, correspond
  exactly to physical hits at the respective ticks. The epochs cover
  the infinite raw trajectory.

`Ready.live` excludes empty-tape halting of the scanner itself.
`Ready.exhaustion` and `Ready.unique` apply the separate Drain
compiler to obtain empty-tape halting and a unique final singleton.

For `pair n m` the window length is `2n+2m+6`. With sufficient
clock, `first` proves a positive mark follows exactly `2m` consecutive
fresh negative probes whenever `m ≤ n`. The initial raw tape splits
as `beforeTape k n ++ afterTape m`. Hold the clock fixed for a
finite collection of sufficiently large pairs. The comparison
distinguishes every two left prefixes by a shared right suffix, even
under any minimum bound on both parameters. Thus `separate` rules
out every finite-state classifier agreeing on those comparisons.
In particular the raw marked language and the physical detector
language under `code` are both nonregular. The same holds for
empty-tape acceptance as a predicate of the input to Drain.

## Replay

```sh
python -m research compass_bell_aperture_seven_shore 3 2 --ticks 12 --timed
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_shore.py
```

The first four tickets have phase 0. The first mark occurs at tick 4,
at raw index 1141787400001 in this replay. The timed accelerator adds
24 base widths for each ticket to Well's cost. Tests compare it to
literal binary passes skipping only runs of zero heads, and check
complete decoded windows against an independent packed Rule 30 orbit.
The numerical timing formula is a replay aid. The Lean proofs use exact
existential binary indices and inequalities.
