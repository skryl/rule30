# A moving head and stationary B75 alarm on one assisted film

[Lean endpoint](../../../Rule30/TrackDuetResult.lean) · [Runner](track_duet.py) · [Tests](../../../tests/python/track/test_track_duet.py)

Duet connects a raw eight-phase latch to the stationary B75 meter. The
same binary rows furnish each moving head measurement and every stationary
answer. The procedure starts from a literal input between fixed periodic
tails. It needs neither a second board nor a precomputed list of dates.

**This is still assisted.** An external controller searches and compares
moving cells, keeps unbounded timing and length registers, and clears site
−3 at every command. A finite listener strobes at a fixed period, skips
the first pulse and combines three answers. Without those interventions
we have no halt equivalence. Rule 30 universality remains open.

## What is proved

`TrackDuet.assisted` gives one fixed encoding for every finite two-counter
program and every starting configuration. With the fixed eight-rule
`Latch.Fixed.program` and its input compiler, the assisted protocol below
raises its alarm iff the two-counter computation halts. `script` covers
the other fixed latch table. The underlying latch keeps executing after
a simulated halt. It never needs to interpret an empty queue.

More generally, for **every** valid B75 installation, **every** latch
emitter and **every** starting gap index n, `eventual` proves the existence
of a triple starting at or after n iff the source proposition holds.
`periodic` proves eventual triple starts exactly every 40 gaps in the
positive case. The negative case excludes every triple from the beginning.
The recurrence counts commands, not elapsed physical ticks.

The head-reading result `measuredHere` applies to any cyclic tag table and
input for which the raw queue never empties. Soundness of the triple as a
halt test additionally uses the latch theorem. The command times here
differ from the original Walker dates. The proved equality is of the
gap-acceptance bits, with no assertion that either original orbit contains
the other's signals.

## One timeline

Let B = 524288 be a B75 return period and S = 8B. Place its usual fixed
western stock and phase-zero word, then write each input bit b as 0b
starting at site 12. A final 1 in the next pair's first position marks
the end E. Everything further east is blank. The load has length
linear in the input. `TrackDuet.fixed` proves that a single fixed
periodic-tail encoding works for all input lengths. The proof uses the
existing B75 western periodicity theorem.

Read the input once at boot. Encode a word by mapping 0 to 4 and 1 to 6
in little-endian octal. Write C(u) for that number, with C(empty) = 0.
Set the first pulse date to S(C(u)+1) and the extent register to 3|u|.
At any pulse date take the ordinary pre-edit row, clear its high site −3,
and apply the usual Rule 30 step. All other ticks use the ordinary step.

At command k use T = S·8^k. For clarity the correctness proof names the
actual queue uₖ. The following formula is an invariant, never an input
to the next-date routine.

```text
sₖ = T·(C(uₖ)+1)
```

1. Compare site 6 at 3T+d to site 6−2T at T+d for d = 0, B, 2B, 3B.
   Choose the first unequal pair.
2. At those two times scan from E+3T+d down to 6 in the later row,
   comparing against the cell 2T sites west in the earlier row. Stop
   at the first mismatch j. Remember the later value there.
3. At sₖ+d inspect site j+sₖ−3T. Equality with the remembered value
   means head 1. Inequality means head 0.
4. Let v be the appendant selected by this head and command phase, empty
   on a zero head. For extent r, update the date and then the extent.

```text
sₖ₊₁ = sₖ + S·((1 if head else 3)·8^k + 2^r·C(v))
r'   = r + 3|v|
```

The controller is [recursive](../../../Rule30/TrackDuetController.lean).
Its finite replay uses only previously issued pulses through k.
[`samePrefix`](../../../Rule30/TrackDuetSame.lean) proves that this is the
very same history through the next pre-edit row. All calibration and
head observations occur strictly before the next pulse. Implementations
can save old measurements as the film advances. In particular, some scale
calibrations may occur before an earlier command has been issued.

## Why the pin cannot spoil the read

Every nonempty queue has leading octal digit 4 or 6. Its scaled date
strictly avoids **every** interval [T,4T], even the bands for other k.
This gives a quiet calibration interval. The B75 phase changes at each B
during that interval. Any four successive phase readings at site 6
include both bit values. The earlier western comparison site always
returns to the same stock value. Hence step 1 succeeds. Beyond the
eastern search bound both rows are blank.

For ordinary Rule 30, a rightmost mismatch moves exactly one cell east
per tick. On the later side it starts east of all pin edits. On the
earlier side the translated mismatch can start far west. The first 2T
ticks are safe because of the quiet band and d ≤ 3B. After those ticks
this side too has passed the pin. [Propagation](../../../Rule30/TrackDuetPropagate.lean)
therefore continues indefinitely despite all subsequent edits.

On its speed-one ray the remembered bit flips every 2T ticks. If the
current queue is b followed by v, the number of flips by step 3 is
1+b+4C(v). This proves the head test. It also shows why the controller
still carries substantial computational information. The date itself
encodes the queue. The ray need not be a unique causal store of that data.

## Stationary output

Look at sites −2 and −1 one tick after each multiple of B. At these
samples −2 is low exactly at interventions. No timetable is needed.
Ignore the first intervention. Each later one gives a mark if −1 is
also low. The B75 meter has physically tested whether the preceding
gap is congruent to 0, 1, 2 or 4 modulo 7. Duet's power-of-two scaling
and the Walker's extra multiple of 7 preserve that predicate.

A triple is a mark at gap indices k, k+10 and k+20. A twenty-bit shift
register filled only on pulse arrivals suffices. This last operation
and the fixed sampling phase remain external. Silence is proved for
the specified detector, with no claim about off-phase occurrences of 00.

## Reproduction

```sh
lake build Rule30.TrackDuetResult
make orbit_fast
python -m research track_duet
python -m unittest discover -s tests -p test_track_duet.py
```

The raw finite demonstration compresses B to one tick and uses a short
western fixture. The binary head sequence 1101 is read at dates 56, 2496,
27136 and 28672. All four pin changes and readings are cross-checked in
one exact light cone. That small fixture does **not** implement the
524288-tick B75 meter. Without the native executable only the first
command of the compressed demonstration runs.

The separate latch test checks all fourteen physical pin contacts for
the seven possible phases, then uses the proved ray recurrence for
astronomical dates and checks against the independent Walker schedule.
For editable payload 010 and 360 gaps, input 00000 gives triple end
indices 210, 220, 260, 300, 340 while 00100 gives none. These finite
examples illustrate the mechanism. The all-time claim for compiled
inputs comes from Lean.
