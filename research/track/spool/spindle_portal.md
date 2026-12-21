# A timed growing register and a physical OR/NAND switch

[PortalPair](../../../Rule30/TrackSpoolSpindlePortalPair.lean) puts a
[Restart script](../../../Rule30/GridRevisitClockRailCounterRestartScript.lean)
and the [Compass register](../../../Rule30/WatchHeadPilot.lean) on one
finite patch of an otherwise blank Rule 30 line. Every visit uses that
same orbit. A generated carry bit controls the next rank, repeatedly.
An independent incoming signal can reach these same bits and select a
new operation on them.

The demonstrated selector is **one release per run**. It can act after
arbitrarily many register updates. There is no proof yet of restarting
the timer from the written result or independently addressing two
unbounded stores.

## What to watch

All sites below are physical Rule 30 cells. Relative ray `z` at absolute
tick `t` means site `t − cut − 31 + z`, moving right one site per tick.
The low and high operands of the demonstrated gate are on rays −15 and
−16. Ray −17 is its target.

```text
        −17      −16      −15      −14 … −3        −2   −1    0    1
visit     0        b        a         zeros          1    1    0   ¬h
  +1                                                      h
  +8    a=b      a XOR b   a XOR ¬h
  +9     u

u = a OR b     while the timer runs (h = 0)
u = NAND(a,b)  on release            (h = 1)
```

This layout holds at every visit whose phase is even, through release,
for the aligned counts below. The value at +9 follows from **one more
Rule 30 update** of the three cells at +8. In between writes the
register evolves normally. During an uninterrupted 64-tick interval
the same operands advance as

```text
(a,b) → (¬a, b XOR ¬a)     00 → 11 → 01 → 10 → 00.
```

[Write](../../../Rule30/TrackSpoolSpindlePortalWrite.lean) proves the
operand update, the previously clear target, the OR/NAND write and
two causal tests. In one diagnostic run a flip of ray −15 at a visit
changes the high operand after 64 ticks. In a separate run a flip of
the generated ray −1 at visit +1 selects the other operation. The
output changes exactly when the two operands agree. The unedited
computation requires neither intervention.

## Replay

Build `orbit_fast` and run these commands from the repository root.

```sh
python -m research.track.spool.spindle_portal --pair 11 --pin 0
python -m research.track.spool.spindle_portal --pair 11 --pin 1
python -m research.track.spool.spindle_portal --pair 11 --pin 0 --edit low --visit 13
python -m research.track.spool.spindle_portal --pair 11 --pin 0 --edit release --visit 15
python -m unittest tests.python.track.test_track_spool_spindle_portal
```

The two unedited preparations differ only at site −2. The replay samples
raw windows via the fast orbit runner. The column `origin` gives the
absolute site of ray 0 at that visit. The three +8 bits are ordered
west to east.

| Observation for pair 11 | Tick | Site(s) | Pin 0 | Pin 1 |
|---|---:|---:|---|---|
| Earlier operands, low then high | 57578 | −24142, −24143 | 00 | 00 |
| New operands, low then high | 57642 | −24078, −24079 | 11 | 11 |
| Release | 57643 | −24063 | 1 | 0 |
| Three-cell neighborhood | 57650 | −24072…−24070 | 101 | 100 |
| Written bit | 57651 | −24071 | 0 | 1 |

The [AVX replay tests](../../../tests/python/track/test_track_spool_spindle_portal.py)
cover all eight gate inputs, separated control edits, earlier
operand edits, the register clock and both timer parities. Use
`--groups k` with `--pair` to choose a longer common delay. The
selected gate then runs at visit `15*k`.

## Encoding and cost

* The [adapter](../../../Rule30/TrackSpoolSpindlePortal.lean) uses the
  32-bit word `0xabeba99f`, low bit first from east to west. One
  incoming fifteen-tick block changes it to `0x5413699f`, and the next
  changes it back. The outgoing trit is hot at even local times and
  warm at odd times. The [first deviation](../../../Rule30/TrackSpoolSpindlePortalRun.lean)
  for count `C` occurs at `15*C+23` (cold for even C) or `15*C+24`
  (hot for odd C). Both cases occur on an odd tick.
* A visit `s` occurs at local time `32*s+23`. The previously chosen
  phase `r` initializes the west from a checkerboard evolved for
  `480*r+458` steps. Until the incoming release, the register at each
  visit has phase `15*(r+1)+s`. For an aligned count `C=32*k`, the
  terminal visit therefore has phase `15*(r+1+k)`. The [release
  theorem](../../../Rule30/TrackSpoolSpindlePortalStop.lean) gives
  ray −1 one tick later equal to `s=15*k` on every such visit.
* In the paired program the script is `1?`, then 31 charges `1`,
  then `32*k` increments `+`. The input pin is a marker bit. The
  first charge uses it, the test reads the resulting count, and
  subsequent charges read that generated marker. The total count is
  `32*(k+pin)`. At the common visit `15*k` the pin selects release
  versus continuation. The register preload for operand bits a,b is
  `(2*a+4*b-k-1) mod 8`, independent of the pin. This is a two-bit
  phase encoding. It does not provide a general random-access loader.
* For any valid script of length n, [Bound](../../../Rule30/TrackSpoolSpindlePortalBound.lean)
  gives at most `1876*n+150` starting sites and `1290*n+28` ticks
  through the first deviation. Allow nine more ticks for the gate.
  The demonstrated paired family uses constant-size preload choices.
  The Python preparation transposes inverse histories by parallel
  bit operations on integers. A direct bit implementation uses
  quadratic work in n. The initializer uses the command sequence,
  preload and pin, with no simulated counter results. The paired
  example at k=1 occupies 85,702 sites and its switch writes at
  tick 57,651.

## What grows

At rank j, a visit whose phase is `2^j*m` carries the low control
`m mod 2`. After `32*2^j` ticks the low bit flips. The next rank
is XORed with the previous low bit and a fixed orientation for j.
[Action](../../../Rule30/TrackSpoolSpindlePortalAction.lean) proves
that swapping just the generated control packet preserves its initial
high bit and all the timing rays, then changes the resulting high bit.
The packet can span several sites. [Single](../../../Rule30/TrackSpoolSpindlePortalSingle.lean)
checks that rank one needs exactly one site.

[Loop](../../../Rule30/TrackSpoolSpindlePortalLoop.lean) gives one
length-indexed family. For parameter k and the active input, each rank
j has the guarantee for all m satisfying `2^j*(m+2) ≤ k` on the same
run. A logarithmic number of ranks fit in linear time. They are
coupled through one register phase. This growth alone does not
establish log-space computation.

[Route](../../../Rule30/TrackSpoolSpindlePortalRoute.lean) follows
the release along the left-moving light front through the blank
interval of a selected rank. At an odd-distance tap it XORs into the
stored bit up to a known parity. At an even-distance tap that stored
bit controls whether a one-cell change to the signal affects the next
ray. This argument does not rely on any extension of the incoming
clock beyond the first deviation.

The comparisons of whole bands, phase labels and replay stop times
are external observations. The release cell, adjacent operand update
and selected write are intrinsic. A fixed stationary halt alarm for
a universal computation and a reusable post-release instruction
path remain open.
