# A sequence of generated comparisons at thirteen ticks per command

[Series.sim](../../../Rule30/CompassBellCrestGridSeriesSimulation.lean)
uses the [Grid table](../crest_grid_pace/README.md) on one
binary tape containing arbitrarily many independent selections.
At height h, choose a threshold n with 0 ≤ n < 2^h and a mask
of length 2^h−1. At every index i the question is whether the
mask bit is high and i < n. Each index has its own possible
first reporting command.

The ordinary Rule 30 detector is still **01 at sites 0 and 1**,
observed on every tick. Every binary tag command takes exactly
13 ticks. Site 2 at offset 10 holds the actual head at each
live visit to phase 15. It controls the next detector value.
The first mark gives the first 01 at offset 11 of that command.
If there is no such index, the queue grows without bound and
the detector is silent forever.

[Series.unbounded](../../../Rule30/CompassBellCrestGridSeriesTests.lean)
gives an arbitrary number of different first report times at a
single fixed height and threshold. For a concrete instance take
h = 2 and n = 3.

| Mask | First selected index | Binary command | First physical 01 |
| --- | ---: | ---: | ---: |
| 111 | 0 | 191967 | 2495582 |
| 011 | 1 | 212091 | 2757194 |
| 001 | 2 | 232215 | 3018806 |
| 000 | none | never | never |

Moving from one row of this table to the next changes exactly
one physical cell at installation. Every later site is held
fixed. These are separate ordinary Rule 30 runs.

## A single cyclic tag computation

Write H = 2^h and define the Grid block

    T(m,n) = C^(3^h) U^m D^n N^(H−n) V^n N^(H−m) W^m G^(3^h) P.

In increasing index order use 43 copies of T(i,n) at a selected
index i, and 43 copies of T(H−1,n) otherwise. Finish with one
sentinel stage of 43 copies of T(H−1,n). This uses the same
36 binary appendants throughout and omits the inert X suffix
of Pace.

Each of the first h passes is unmarked and restores the phase
after every block. A lost comparison symbol writes one N on
the mirrored side. A surviving pair writes the two 18-bit
symbols. Thus every block keeps its prescribed size, whatever
the operands. The data tail follows the growing Thue–Morse
substitution.

Set

    S(h) = Σ_{d<h} (3^(h−d) + 2H + 2^d)
    A(h,i) = H S(h) + (1+3H)i.

After these passes every block has length 36(1+3H). At each
stage reached the first 15 bits consume the leading C and
three low bits. The next bit is high exactly when the two
reduced counts compare strictly. At absolute command

    J(h,i) = 15 + 1548 A(h,i)

the literal head equals the conjunction of the selection bit
and i < n. This is [Bank.decision](../../../Rule30/CompassBellCrestGridSeriesTests.lean).
The first qualifying stage marks. On a completely negative
input the entire comparison pass finishes and only the growing
tail remains.

## The physical row

The [parser](../../../Rule30/CompassBellCrestGridSeriesRead.lean) recovers h
from the first run of C tokens. It counts U and D at two fixed
offsets in the first block of each known-size stage. It reads
the common n once and each m separately. It neither computes
the first qualifying index nor runs the queue.

Start with the single period-533 background of the
[Canal comparison](../../../Rule30/WatchHeadCanalCompareGeometry.lean).
Define p(i) = 12 A(h,i). Flip

* site 533 p(n)+55 for the threshold,
* site 533 p(i)+61 for each selected index i,
* site 533 p(H−1)+61 for the fixed sentinel.

Repeated copies of the sentinel position count as one defect.
The [port theorem](../../../Rule30/CompassBellCrestGridSeriesPorts.lean)
shows exactly which individual sites depend on each mask bit.
The [independence theorem](../../../Rule30/CompassBellCrestGridSeriesInputs.lean)
shows that changing n alone moves only the first defect. Patch
length and source length are both O(6^h).

The earliest occupied period admits an arbitrary suffix by
[Series.front](../../../Rule30/CompassBellCrestGridSeriesSignal.lean).
A selected site preceding the threshold creates a pulse. A
threshold first or a tie establishes a permanent lock. The pulse
reaches the detector at 206+1677 p(i), exactly 13 J(h,i)+11.
Repeating blocks 43 times gives this integral timing identity.

[Series.unique](../../../Rule30/CompassBellCrestGridSeriesUnique.lean)
proves that the full row before or at the first alarm determines
both the input and the elapsed time. The outermost sentinel
separates possible height bands. On a negative orbit a permanent
lock prevents a fresh installation from recurring. On a positive
orbit the first report time precludes recurrence at a higher band.

[Series.nonregular](../../../Rule30/CompassBellCrestGridSeriesRegular.lean)
rules out a finite scan of the literal binary source tapes, even
if required to work only after any prescribed number of skipped
stages. This statement concerns the source representation.
The order of defects is readable from the installed patch.

## Extra physical packets on a silent run

[Series.rejects](../../../Rule30/CompassBellCrestGridSeriesNoise.lean)
proves a stronger rejection test. For any N one silent bank
contains at least N simultaneous local 01 reports, each with
the full 16-bit packet 0xADB. Each of those packets reaches
at least N successive stations. At station d the local first
01 is at tick 206+129d and the packet has moved 41d sites to
the west. Distinct packets are spatially separated. The actual
stationary detector at 0 and 1 remains silent forever.

Choose threshold zero and select every index. At the first
occupied period the tie establishes a permanent lock. The
other selected periods reproduce an ordinary positive launch.
[Series.window](../../../Rule30/CompassBellCrestGridSeriesWindow.lean)
checks the complete backward cone of each local measurement
against a reporting reference. These local witnesses use the
unmodified trajectory.

[Series.causal](../../../Rule30/CompassBellCrestGridSeriesCause.lean)
also isolates an earlier decision. At tick 151 the site 15
steps into the first occupied period contains an active-low
bit. In a diagnostic run, setting it high guarantees silence
from then on and setting it low guarantees a later stationary
report. Its location is part of the proof. The ordinary detector
uses neither the location nor the bit as an external input.

All tests share one threshold. Physically the earliest occupied
period decides the result. There is no repeated rearming after
a failed occupied comparison. The full tape is described by the
passive simulation relation. The result gives neither general
physical queue storage nor universality.

## Checks

```sh
lake build Rule30.CompassBellCrestGridSeriesInputs
python -m unittest discover -s tests -p test_compass_bell_crest_grid_series.py
python -m research compass_bell_crest_grid_series 1 1 1
python -m research compass_bell_crest_grid_series 2 3 011
```

The final example runs a literal binary deque and checks 5892
live phase-15 heads against the physical orbit. The independent
AVX512 replay sampled all ticks through 3280730. Its first report
was at 2757194. The large replay is outside the short tests.
The short tests check ten local packet observations through
tick 722 on one negative bank and a full detector trace for
the smallest positive example.
