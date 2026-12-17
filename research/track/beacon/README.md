# Five observations of one moving ray

`Rule30.TrackBeacon.fixed` compiles any finite two-counter program
and configuration to a finite patch on blank exteriors. An external
reader can choose **any one** of five signals. Each choice reports
exactly when the program halts. Four signals occur on genuine live
commands. The fifth occurs on the first empty visit.

The clock, reader and tap addresses are independent of the program and
input. The five reports all sample a single right-moving Rule 30 ray.
The reader finds the samples without knowing when the source will halt.
It computes the visit times, maintains unbounded counters, and moves its
probes. This gives a moving observation theorem. A continuously armed
local receiver and the exclusion of off-schedule triggers remain open.

## What the reader sees

Write `K` for the first command index with empty tape. At command `k`
the five presence probes have ranks `3(k+i)+1` for `i = 0,…,4`.
A rank `r` refers to the moving site `clock.tap r`, physically at
`t + clock.tap r` at tick `t`. Read from left to right in **rank**
order, and stop at the first low.

| Visit | Presence prefix | Index chosen by the first low |
| --- | --- | --- |
| Before K−4 | 11111 | None |
| K−4 | 11110 | 4 |
| K−3 | 1110 | 3 |
| K−2 | 110 | 2 |
| K−1 | 10 | 1 |
| K | 0 | 0 |

In every reporting row the physical low has rank `3K+1`. The table
leaves later probes unspecified after the first low. Without a halt
there are infinitely many visits and every presence probe is high
at every visit. These claims are proved in `exactAt`, `send`,
`earlier`, `ordered`, `train` and `endless`.

The eight-rule source is `Track.Shape.table P`. Its raw input is a
string of `X` records from `Weave.input`. Every true bit in every
input record and appendant has at least four cells to its right.
Concatenating words and deleting the first bit preserve this property.
A tape with at most four cells can only be a string of zeros, and no
step can reduce the length by more than one. This proves the countdown
at every command, including midway through a sweep. Any nonempty
encoded input has length at least eight. No extra terminal command
or output channel has been added to the source.

## How a visit works

The period-one reference starts from two adjacent ones at sites
−1 and 0. Let `q.row a` be its frame after `a` ticks in coordinates
moving right at speed one. The rank-`r` tap is the rightmost
difference between the reference and its frame after `2^r` ticks.
Increasing the age by `2^r` complements the tap at every age and
leaves all lower ranks unchanged. The same proof works with any
certified `Fast.Clock`, counting ages in its strobes.

The program payload `P` and the raw tape `u` are encoded together.

```text
code(P, [])   = 32768 * Queue.body(P)
code(P, b::u) = 2 + 16384*b + 8*code(P,u)
age(k,P,u)    = 8^k * (bias(k) + code(P,u))
```

Each present cell contributes a one at its presence rank.
The head contributes its data bit at rank `3k+14`. All later data
are above these six ranks. For each address `k`, start the bias at
16385 and visit offsets 1, 4, 7, 10, 13 and 14 in order. The reference
for a probe has the earlier presence bits set. If that reference tap
is high, add the corresponding power of two to the bias. Each adjustment
sets the reference tap low and preserves all earlier choices. The
calibration uses the reference alone. `presence` and `datum` then
give the literal bit values used at a visit.

The installer evolves the reference to `age(0,P,Weave.input w)`
in its moving frame. This can demand enormous time and space. The
theorem `blank` bounds the resulting finite support. The initial
reader can recover the payload and size by enumerating candidate
pairs and comparing finite bands. `decoded` gives existence and
uniqueness on the prepared rows. After initialization `Visit.next`
uses only the following information.

* The first presence probe tells whether a command remains.
* If all five probes are high, the rank `3k+14` tap supplies the head.
  Otherwise the guard forces a zero head.
* The source phase `k mod 8` and this bit determine the output `v`.
  The reader updates the size from `n` to `n−1+length(v)`.

With head `b` and nonempty tape, the wait in strobes is

```text
8^k * (8*bias(k+1) − bias(k) − 2 − 16384*b
       + 8^n * (code(P,v) − code(P,[]))).
```

The old suffix cancels. The wait is strictly positive. `launch`
identifies the entire new frame with the age for the actual next
tape, and `reaches` and `unique` prove coverage and uniqueness.
The moving frame contains the remaining tape. The reader never
decodes it again.

## Scope and replay

`Rule30/TrackBeaconTwo.lean` gives `binary` and `twin` for the
two source compilers. `fixed` and `fixedBurst` use the fixed
Twin interpreter and the same two-cell reference for every instance.
The construction changes the physical preparation from the existing
moving Queue implementation. The two reductions share the raw
eight-rule source. The five visits provide five sampling opportunities.
Delivery to a rearming oscillator is a separate problem.

Run `python -m research track_beacon` and
`python -m unittest discover -s tests -p test_track_beacon.py`.
The script evolves a finite moving strip directly by Rule 30. It
reduces times modulo the proved period of the highest inspected tap.
It checks the first three visits of two legal encoded inputs. A
separate fresh four-zero preparation shows all five low prefixes
at moving site −37. An independent literal CTS run on payload 10
and word 1 reaches its final five visits at 44 through 48. The
small raw replay does not evolve that whole encoded run to exhaustion.
The Lean proofs cover all visits without a depth restriction.
