# One moving bit reader at physical speed

The externally clocked [two-counter program](../probe_duo/README.md)
can run with one head that either stays still or moves one physical
cell east per tick. Every sample is a bit on that path in a single
unedited Rule 30 orbit. In particular the reader never needs to
return east faster than a Rule 30 signal.

Program control and timing are still external. Persistent observer
data are the finite program label, two field widths, head depth
and a four-bit phase. Temporary counters include an observed zero
date that can encode both magnitudes. The path and its readings
are physically causal. Implementing that observer and a stationary
halt detector within Rule 30 remains open.

## From a blank interval to one ray

Ray j means physical site t+j at tick t. On this ray the next bit
is the current bit XOR the OR of its two eastern neighbors.
Consecutive zeros force those two neighbors to be zero too.
Induction gives an exact equivalence for any initial row.

* The next m+1 observations on ray j, including the current one,
  are all zero.
* The current row is blank at every ray from j through j+2m.

Apply this to an enlarged zero test from the
[one-bit sweep](../probe_sweep/README.md). Let C be the current
joint capacity, W = 2C and d the position of the first ray that
changes after C visits, counted west from −7. Each visit takes
256 ticks. At a zero of order W the low digit must be zero and
the interval from ray −7−d through −7 must be blank.

Every W is divisible by 16. At visit dates divisible by 16 the
low digit and ray −7 are already zero. A streak on ray −7−d of
length 1+floor(d/2) checks the rest. For odd d, the streak stops
one site before −7 and the phase supplies that bit. A four-bit
phase counter rejects all visits outside this alignment. No
movement back to the low digit is needed.

## One instruction

First, for an increment only, advance W visits plus the stride
of the field being changed. Then locate the needed ray. Compare
the two samples C visits apart on the current ray. If they agree,
move one ray west at the end of the W-visit period. Keep the ray
on the first disagreement. Moving one ray west in one tick means
holding still on the physical lattice.

The first changed ray never moves east when the width grows.
A search starts at the previous position. Its duration is always
a whole number of W-visit periods. Future samples past the
successful comparison cannot alter where the search stopped.

Stay on this ray for 2W visits. Keep a count of consecutive zero
bits and inspect it at the deadlines for each of W possible
candidate visits. The first success gives the same date q used
by the two-counter sweep. That one date supplies the branch,
growth and remaining delay. The spatial bound d < 256W keeps
every deadline inside the two periods.

An instruction moving h rays west costs at most (13+2h)C visits.
Across the entire run the h values sum to the final depth. For
B = X₀ + Y₀ + n and M = (2B+8)(2B+1), the visit date after n
instructions including loading is at most (1+13n+1024M)M.

## Replay

The example starts from (7,1) and uses both kinds of expansion.

| Label | Pair | Visit | Ray | Joint capacity |
| ---: | --- | ---: | ---: | ---: |
| 0 | (7,1) | 15 | −7 | 16 |
| 1 | (8,1) | 504 | −17 | 32 |
| 2 | (8,2) | 872 | −18 | 64 |
| 3 | (7,2) | 1703 | −21 | 64 |
| 4 | (7,1) | 2135 | −21 | 64 |
| 5 | (8,1) | 2648 | −21 | 64 |

The direct replay checks 57,674 sampled bits against a single
independent Rule 30 light cone. A second test follows a loop
through both zero exits.

```sh
lake build Rule30.DoubleTapeProbeBeamCost
make orbit_fast
python3 -B -m research double_tape_probe_beam --confirm
python3 -B -m unittest discover -s tests -p test_double_tape_probe_beam.py
```

The Lean namespace ends in `Counter.Drive.Octet.Mirror.Duo.Beam`.
`streak` proves the spatial and temporal identity. `pulse.correct`,
`scan.local` and `response.room` prove correctness and the sample
deadline. `site.live`, `site.speed` and `continuous` give the
physical path. `simulate` and `extent` cover the whole program.
