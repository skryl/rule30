# Reusing a three-way test on the next block

The [15-tick receiver](spindle_portal_shade.md) can feed a new
instruction directly. Each instruction loads fresh bits and adds them
to the previous result. Its physical output chooses the starting
count for the next one. Lean verifies this for **every finite list**
of blocks, including empty blocks, on one ordinary Rule 30 orbit
with zero exteriors.

The instruction `DATA/TABLE` has three truth-table entries. They
give the new count when the old count plus the number of ones in
DATA is zero, one or at least two. All eight tables work. Examples
include `001` for at least two, `010` for exactly one, and `100`
for zero. Each answer is one bit, initially zero.

## A reused answer in two instructions

```sh
python -m research.track.spool.spindle_portal_shade_junction 11/001 10/001
python -m research.track.spool.spindle_portal_shade_junction 11/001 10/001 --flip 0
python -m unittest tests.python.track.test_track_spool_spindle_portal_shade_junction
```

The first instruction gets two ones, so it emits a one. The second
receives that one and adds its own one. The common patch has 84,858
sites. These readings come from the AVX512 runner. Each location is
an absolute tick and site.

| Event | Tick | Site | Ordinary | Edited |
|---|---:|---:|---:|---:|
| First selection, before any edit | 1,097 | −487 | 1 | 1 |
| Reissued count | 9,651 | −4,268 | 1 | 0 |
| Second selection | 10,744 | −4,738 | 1 | 0 |
| Final result | 58,898 | −25,959 | 1 | 0 |

The diagnostic run changes one generated cell at tick 1,097 after
sampling it. The later reads demonstrate the causal link. No edit or
reload occurs in the ordinary run. Changing one initial data bit
affects only its own 713-site record on the prepared row.

## How it works

Number rays from east to west. Ray d at tick t is site `t−d`. Start
at tick 4, ray 22. For a block of m data bits, entered at tick t and
ray n, the sum reaches tick `j = t+495m`, ray `p = n+713m`. The
following hardware is independent of the data and previous results.

| Tick | Ray | Observation |
|---|---|---|
| j | p−1 | The sum is nonzero |
| j+97 | p+126, p+127 | Three-way label, coded 2, 0, 1 respectively |
| j+103 | p+136 | Selected bit before the polarity adapter |
| j+603 | p+869 | Complement of the new count |
| Next start | Next ray minus one | New count |

For the label, the second cell being high means 2. Otherwise the
first cell supplies 0 or 1. The 89-ray receiver converts the incoming
count to repeated copies of U. A further 39 rays expose the three
labels after a common 37-tick history. Their next six trits are
`201212`, `020212`, and `122021`. Four 9-ray selectors with words
181 through 184 select none or a single label. The polarity adapter
complements the result when the table has two or three ones.
A charge record and a guard restore the original low marker and
load that selected count.

The spacer restores the same raw data interface. Set
`τ = j+737` and `r = ceil(τ/120)+1`. The next start is tick
`τ+495r`, ray `p+1064+713r`. For the final pair T,N the answer is
the actual bit at tick T and site `T−N+1`. Initially only sites
`1−N` through 0 can be nonzero. Record templates use one of 15 phases.
The processor and spacer depend on the predicate and the block
length schedule. The installer never examines a sum.

## Cost and limits

For a fixed number of tests the width and time are linear in total
data length. The spacer currently multiplies elapsed time by about
5.125 at each test. Logarithmically many tests still allow polynomial
space and time for preparation and replay. The reference installer
uses a quadratic upper bound in patch width for the inverse sweeps.
This interface preserves a single answer bit across tests and consumes
the larger count. It does not yet provide a growing register of reusable
bits or an unbounded program on a fixed periodic tail. The
[quotient bank](spindle_portal_shade_binary.md) exposes additional
digits, but joining them into this feedback path remains open. The
final cell is a scheduled observation, without a stationary alarm.

## Lean results

- [Junction](../../../Rule30/TrackSpoolSpindlePortalShadeJunction.lean)
  verifies the common prefix and three conditional continuations.
- [Select](../../../Rule30/TrackSpoolSpindlePortalShadeJunctionSelect.lean)
  and [Restore](../../../Rule30/TrackSpoolSpindlePortalShadeJunctionRestore.lean)
  implement the eight queries and active return.
- [PadStage](../../../Rule30/TrackSpoolSpindlePortalShadeJunctionPadStage.lean)
  proves the new count, marker and restored interface.
- [PadList.answer](../../../Rule30/TrackSpoolSpindlePortalShadeJunctionPadList.lean)
  proves the final raw result on the finite row.
- [PadOrbit](../../../Rule30/TrackSpoolSpindlePortalShadeJunctionPadOrbit.lean)
  gives the disjoint data slots, common hardware and intermediate cells
  of any stage. The optional diagnostic replay is a separate test.
