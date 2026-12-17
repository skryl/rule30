# Stationary observation of the universal eight-phase Queue

The ordinary [Queue installation](../../compass_queue/overview/README.md) runs unchanged on
blank tails. A listener at sites **0 and 1** can recover every generated
head and report once on precisely the terminating inputs of either
complete compiler. With a delayed report it can discard **all** prior
samples on every command. Only the wait until the next reading needs
to cross a command boundary.

The listener still has an unbounded finite word of measurements between
decisions, a countdown, and external arithmetic. Its processing time is
separate from raw CA time. A fixed finite local marker of termination on
this universal installation remains open.

## Where the result is checked

Import `Rule30.TrackLyricWestProbeSign`. The theorem names below are
relative to `Rule30.TrackLyric.West`.

| Listener | Complete CM2 correctness | What the listener retains |
|---|---|---|
| Fresh interval at 0 and 1 | `Probe.Stretch.fixed`, `twin` | A countdown and just the pairs since the last decision |
| Exact launch at 0 and 1 | `Probe.Roll.fixed`, `twin` | End address, countdown and a rolling suffix of pairs |
| Direct projection at 0 | `Station.fixed`, `twin` | Strobe count, deferred duration during the survey and a growing table of phase corrections |

Each row covers every CM2 program, label and pair of counters. The first
two listeners start with an origin-only survey and use the same two
absolute cells thereafter. The physical program, input patch, and
trajectory are identical in all three rows.

## What a fresh interval tells us

Write `P` for the Queue panel period and `w` for the raw CTS tape of
length `N`. Let `B([])=0` and `B(b::u)=4+2b+8 B(u)`. Put `E=B(w)+1`.
The initial leftmost one of the installed patch is at `−M`, where
`M=2(PE+1)`. At the genuine launch of command `k`, the elapsed raw
time `t`, surviving tape `v` and end address `n=k+|v|` obey

    t/P + E = 8^k (B(v)+1).

Neither the input nor those variables enter the live sensor. On a
block of adjacent raw pairs ending at time T, start with the most recent
pair at depth zero. Propagate the following diagonal in chronological
order, limiting depth to the number of preceding pairs in this block.

    V_T(0)   = (x_T(0), x_T(1))
    V_T(d+1) = (V_T(d).first XOR (V_(T−1)(d).first OR V_(T−1)(d).second),
                V_(T−1)(d).first)

By Rule 30 itself, this is the pair at sites `−d,1−d` at time `T−d`
(`Probe.raw`). The last nonzero pair lies at depth `H=ceil((T+M)/2)`
whenever the block spans that depth. This follows from the physical
left edge moving west one cell per tick (`Probe.short`). In particular
the signal being measured is a feature of the expanding western edge.
The queue interpretation requires the right appointment.

For the fresh listener, assign each true launch the later date

    S(k,n) = (2^k − 1) 8^(n+1)
    T      = t + P S(k,n).

The formula characterizes the resulting schedule in the proof. The
listener receives no external command starts. Given its previous wait
it simply collects every pair until that wait expires. At each visit
`T ≥ 2 T_previous + M + 2` (`Stretch.laterWide`). Thus the pairs
strictly after the previous visit and through T suffice, even if that
command wrote nothing. There is no overlap between successive words.

From that word alone the physical gauge is

    x = (2H−2)/P = S(k,n) + h
    h = E + 8^k (B(v)+1).

The leading k one-bits can be removed without knowing k or n. For
`U(x)=2^(floor(log₂ x)+1)`, compute `r=U(x)−x`, then `h=U(r)−r`.
The next facts are `Stretch.decode`, `Probe.decoded` and `Probe.reading`.

* The index of the first odd octal digit of h−1, starting at the low
  end with index zero, is the command number k.
* `floor((h−1)/8^k) mod 16` is 1 on an empty tape, 5 or 9 on zero,
  and 7 or 13 on one. Before the original input is exhausted its
  surviving suffix contributes the same leading glyph twice.
* On a nonempty tape, the octal width of h is n. This uses the initial
  productive write, which every complete compilation makes.

On empty, signal and finish. Otherwise let z be the appendant of the
current rule if the head is one, and the empty word if the head is
zero. The sole outgoing delay is

    P [c 8^k + 8^n B(z) + S(k+1,n+|z|) − S(k,n)],

where c is 1 on one and 3 on zero. This uses the fixed table of output
lengths and weights. Discard the samples, measured rank, head and
indices. `Stretch.update` then only counts down and appends new pairs.
The proof `Stretch.contact` gives the exact state at the next decision.

`Stretch.actual` and `Stretch.unique` identify the sole report with a
true empty opening. The date satisfies `T ≤ 16·2^k·t` and
`P(2^k)^3 < 2t`, so the raw observation time is O(t^(4/3)) for fixed
P. Processing a word of length L by the displayed recurrence takes
O(L²) elementary Boolean work and O(L) bits of space. There is no
assumption that this external work fits in one CA step.

## A regular binary test of the physical depth

`Stretch.visited` proves every timer expiration is genuine, including
on infinite runs. At those expirations a simple test of H alone
suffices. Skip all leading one-bits of its binary representation. The
next three bits are **001 on empty or 000 on live**. For example, the
two depths 17,889 and 51,425 below start with 1000 and 11001 respectively.

Indeed, P/2 is a power of two, so H has k leading ones and then the
ordinary rank scaled by P/2, with a final one added. On a terminal
visit h reaches the threshold `8^n`. On live visits it is strictly
below this threshold. Both lie below `2·8^n` and the spread in h is
wide enough to absorb the last one. See `Stretch.preamble`,
`Stretch.fixedSign` and `Stretch.twinSign`. The test applies at
expiration and to the depth of a recovered diagonal. It is not a
three-bit pattern in the raw temporal trace.

## Why the new pairs matter

`Stretch.necessary` concerns genuine inputs of every fixed CM2 table.
For each A there are two starts at label zero with
`A ≤ x < i ≤ A+5` and `y,j ≤ A+5` having the same input length,
command number, current end address, and previous waiting time.
Immediately after a zero they receive equally long fresh words and
must choose **different next delays**. Thus a function of even those
four integers cannot replace the measurements for this protocol.

This difference occurs in generated data. After consumption of the
initial Weave tape, each original letter b has produced
`00 (!b) b 00000000`. At the first differing generated glyph,
the common earlier generated prefix has already made an additional
productive write. The preceding glyph is zero, so the duration just
completed depends only on k and n. Both bits must give different
new durations even when the high appends nothing (`Stretch.highLow`).

`Stretch.opposite` also gives opposite eventual outcomes. For
`Two.CM.example3` and every Y, some j in {Y,Y+1} works. The start
`(0,1,j)` halts and `(0,0,j+1)` runs forever. Their universal counter
values are `11c` and `13c` for a common factor c. If they straddle a
power of two D, the next pair `143c,169c` lies between 8D and 16D,
giving equal dyadic rank and equal compiled length.

The different replies here are different next waits. The proof
does not imply that the earlier interval length hides the empty
status, which is already determined by k and n. This is a claim
about a receiver that forgets its old data. Other
methods may keep the initial observations or the absolute launch
time. For example, once `k ≥ N`, the original launch time already
satisfies `floor((t/P)/8^k)=B(v)` (`Station.suffix`). The western
edge also carries the initial extent forever. The theorem does not
establish physical feedback from a destroyed queue symbol or a local
terminal pattern.

## Startup and the exact-time alternative

The survey uses site zero. Tap i crosses the origin at
`τ_i = −panel.tap(i)`. When `2^i` divides `E+m`, the physical cleared
tap at tick `Pm`, site `Pm−τ_i`, equals the sample at tick `τ_i` XOR
one fixed-header correction for the residue of `−m` modulo `2^(i+1)`
(`Station.physical`). The proof compares two suffixes agreeing strictly
east of the tap. Their XOR at the moving boundary is preserved by the
local rule. The second suffix has a known zero on the requested strobe.

The correction needs only the lower half of the phase table. Its
upper half is the complement. Entries are bits of one blank-header
orbit, at site `Pd+1` and time `Pd+1+τ_i` for `0 ≤ d < 2^i`.
`Station.only` and `Station.clock` show the full period is necessary
for scalar decoders required to work on every panel phase. This
qualification matters because the compiler need not reach every phase.

Start the survey clock q at zero. On command k project tap `3k+1` at
`m=q+8^k`. A low projection means head one. Otherwise project tap
`3k+2` at `m=q+3·8^k` to distinguish zero from empty. Advance q by
just the pop cost, ignoring writes. The first apparent empty is
exactly N (`Probe.learned`). The two samples are in strictly increasing
order, and the corrections for round k use `6·8^k` bits, all available
from the blank-header orbit before `12P·8^k`. The survey can finish
by `12P·8^N < 12M`.

Both universal compilers begin high and write `001000000000`. Its
weight is 39,268,272,548. The first actual noninitial launch is
`s=P(1+39268272548·8^N)` with end address `N+12`. The fresh listener
discards the survey and starts a single delay at raw tick `32P·8^N`,
ending at `s+P S(1,N+12)`. Further delays use the measured words alone.

The exact-time version `Probe.Roll` instead reads the most recent
`1+9P·8^n/16` pairs at each genuine launch, with no stretch or peeling.
It keeps n, a countdown and a rolling suffix. Every productive write
lasts longer than its entire next window (`Probe.refresh`).
`Roll.ignores` proves a gap between survey and first window is
irrelevant. `Roll.pair`, `Roll.opposite` and `Roll.needsData` give
the corresponding generated-head tests. Here all the distinguishing
samples come strictly after the original tape was consumed.

The direct version `Station` can keep projecting from site zero
instead, even for arbitrary ordinary CTS tapes. It defers writes
during the survey, commits their combined duration at the first
apparent empty, and reuses that same sample pair. Later it advances
the true strobe clock. This recovers genuine moving contacts, often
in advance of their dates. `Station.predictable` explains what the
clock alone can then reveal.

## Replay

The raw checks below are small ordinary panels with P = 64. They
exercise the new measurement on feasible unedited Rule 30 orbits.
The universal inputs are covered by the proofs.

```sh
python -m research track_lyric_probe
python -m research track_lyric_probe --rules 1 --word 10 --through 286784
python -m research track_lyric_probe --rules 1 --word 11 --through 286784
```

| Rules | Input | Tick T | New pairs | H | h | Head | Next delay |
|---|---|---:|---:|---:|---:|---|---:|
| 0 | 1 | 34,880 | 18,496 | 17,889 | 47 | 0 | 67,072 |
| 0 | 1 | 101,952 | 67,072 | 51,425 | 71 | empty | stop |
| 1 | 10 | 286,784 | 155,712 | 145,889 | 463 | 0 | 525,824 |
| 1 | 11 | 286,784 | 155,712 | 146,913 | 495 | 1 | 6,226,432 |

The last two raw controls even have the same absolute decision tick.
They differ on the second original input bit. The generated-glyph
result above is separate.

```sh
python -m research track_lyric_probe --word 01101 --arithmetic 0111 --limit 256
python -m research track_lyric_station --rules 0,10 --word 1
python -m research track_lyric_station --rules 0,10 --word 11
python -m unittest discover -s tests -p 'test_track_lyric_probe.py'
python -m unittest discover -s tests -p 'test_track_lyric_station.py'
```

The first command checks 256 eight-phase visits by arithmetic only.
The direct projection controls use P = 16,384 and 438 correction bits
from the reference orbit through tick 4,177,957. The site-zero date
pairs are (20,23), (28,30), (33,36). Input 1 gives raw 00,11,11 for
heads 1,0,empty. Input 11 gives raw 00,01,00 for 1,1,0. The final
moving contacts are at (time,site) (4,079,616,4,079,580) and
(326,254,592,326,254,556). The larger physical reference check uses
the exact moving-frame period reduction proved in `Station.reduced`.
