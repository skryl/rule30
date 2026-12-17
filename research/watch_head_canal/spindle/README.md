# Spindle

A 40-cell field drives a stationary oscillator on all 15 tapes of length
at most three for the cyclic program `(10, ε)`. The marked event is a
one at phase 1. The ten positives use **seven distinct first-mark
times**. Changing just the actual marked Queue tap at its own launch
prevents every subsequent oscillator loss in all ten cases.

Two runs, `100` and `101`, visit all four command heads with exactly the
same four physical bit values. The latter writes twice before its first
mark. Their marked launches occur 248 ticks apart.

## Installation

Use the ordinary period-533 Canal wall through site 0 and zeros above
site 40. Pack the following word into sites 1 through 40, bit zero at
site 1. Let a, b and c be the first three symbols, padding missing ones
with zero.

```python
x = 0xd3150a869c
if not a:
    x ^= 0x280400280
if b:
    x ^= 0x120244000
if not c:
    x ^= 0x7c55080000
if length in (0, 2):
    x ^= 0x6080000
if length < 2:
    x ^= 0x128000
```

Each of the three data masks is disjoint from the other two. At fixed
length, each cell is constant, one input bit, or its complement. The
last two masks encode length alone. At sites 34, 33, 31 the initial bits
are a, the complement of b, and the complement of c. All inputs run with
the same program, unit moving period and detector.

The mask search was offline. It selected a seed with a sensitive
generated launch on `101`, searched independent switch masks meeting
the other seven three-bit outcomes and their tap interventions, then
fitted the length masks. Thus the constants were chosen using the
entire finite class. Loading a tape uses no source simulation, launch
time, inverse steering, countdown or forward shift.

## Stationary readout

The four sites from −3 through 0 of the receiver follow a 13-tick
rhythm. A first `0010` replaces `0011` exactly when site 0 first differs
from thirteen ticks earlier. The port at sites 4 through 8 tests the
evolving row starting on tick 17 and every thirteen ticks thereafter.
A failed trial yields the first loss eight ticks later. The reader can
simply test for `0010` at every tick without tracking the port phase.

| Tape | First occupied mark | Port misses | First loss | Certified lock |
| --- | ---: | ---: | ---: | ---: |
| Empty | — | forever | — | 39 |
| 0 | — | forever | — | 39 |
| 1 | 17 | 25 | 350 | — |
| 00 | — | forever | — | 91 |
| 01 | 3 | 29 | 402 | — |
| 10 | — | forever | — | 52 |
| 11 | 33 | 32 | 441 | — |
| 000 | — | forever | — | 273 |
| 001 | 77 | 43 | 584 | — |
| 010 | 3 | 17 | 246 | — |
| 011 | 3 | 13 | 194 | — |
| 100 | 83 | 36 | 493 | — |
| 101 | 331 | 128 | 1689 | — |
| 110 | 65 | 32 | 441 | — |
| 111 | 65 | 32 | 441 | — |

A lock is a certificate that every higher continuation preserves the
rhythm forever. The tape `10` continues the productive cycle
`10 → 010 → 10` indefinitely even though the receiver locks at 52.

## Two generated arrivals

The moving Queue reads the header `10` at sites 40 and 41 in its moving
coordinates. It uses the fixed appendant shape `[2,0]` and the binary
age of the initial tape as observer parameters. These parameters do
not enter the physical oscillator detector.

| Command | Time | Absolute tap | Literal bit | Tape on 100 | Tape on 101 |
| ---: | ---: | ---: | ---: | --- | --- |
| 0 | 0 | 34 | 1 | 100 | 101 |
| 1 | 65 | 98 | 0 | 0010 | 0110 |
| 2 | 71 | 102 | 1 | 010 | 110 |
| 3 | 83 or 331 | 113 or 361 | 0 | 10 | 1010 |

The first write creates the symbol that will be marked. At 65 both
tapes miss the marked phase. At 71 the zero head of `100` deletes
while the one head of `101` appends another `10`. Their literal high
at the same site and time illustrates why the moving band matters.

Flipping **any one** of the four listed command cells on its run
removes all occupied-mark parses at that run's first mark date.
The same edit also keeps the oscillator in phase forever. For each
of the first three edits the later band fails all 64 clock residues
at precision six. A separate rightmost-discrepancy argument handles
the fourth. Changing the generated ray at site 95 on tick 65 or site
101 on tick 71 gives the same two conclusions.

Both runs also have a low at site 113 on tick 83. Only `100` admits a
marked parse then. Flipping this site suppresses both alarms. At 331,
only `101` admits a marked parse. Flipping site 361 then suppresses
the loss on `101` and preserves the first loss on `100` at 493. This
last edit is outside the earlier detector's remaining light cone.

## Scope and verification

The result concerns a finite input class. The interventions prove
dependence on the indicated cells. A modified row need not encode an
alternate valid tape. No claim is made that the raw header is the only
cause of the physical signal. The unbounded negative trajectory locks
early and does not demonstrate unlimited openness to later commands.

Import `Rule30.WatchHeadCanalSpindleResult` and use namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle`.
Theorems `result`, `correct`, `firstMark`, `ongoing`, `physical`,
`equalPins`, `succession`, `fullChain`, `windows` and `select` cover
the source, simulation, stationary rhythm and interventions.

```sh
python -m research watch_head_canal_spindle --edits
python -m unittest discover -s tests -p test_watch_head_canal_spindle.py
```

The replay evolves the full ordinary light cone through each loss or
certified lock. The test suite covers fifteen original runs and
twenty-two single-site interventions.
