# One moving cell and nine states

Fix either universal eight-rule cyclic tag interpreter. Compile an arbitrary
two-counter program and initial state into the usual finite binary patch
with blank tails. Let Rule 30 run. Read one cell at every tick, starting
at tick zero. The same nine-state reader works for both interpreters.

* Every terminating program produces reports arbitrarily late.
* A program that runs forever produces **no report at any tick**.
* The cell stays put or moves one step east. Its lag behind the right-moving
  front is between 11 and \(31+\lfloor\log_2 t\rfloor\) for positive \(t\).

The Lean statements [fixedPacked and twinPacked](../../../Rule30/TrackPairReadNinePacked.lean)
quantify over all source tables and states. The address is an **external
clock**. It uses the fixed table to propose deletion histories as a
function of time. No measurement influences that calculation. The reader
gets only the sampled bit, with no time, motion or scheduling information.
This leaves the question of a stationary local halt signal open.

A [late-start guarantee](../beat/README.md) also bounds the wait
between reports. If there is a report at tick t, a reader starting
at any tick c ≥ t will receive a report by tick t times c.

## The entire reader

Start in state 0. Report precisely when reading a zero in state 8.
Then update according to the table, including on a report.

| Current state | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Read 0 | 1 | 2 | 2 | 4 | 5 | 6 | 6 | 8 | 5 |
| Read 1 | 0 | 0 | 3 | 0 | 0 | 3 | 7 | 0 | 0 |

It reports at the end of each occurrence of `001`, at least three zeros,
then `100`. Occurrences may overlap. The shortest success `001000100`
has length nine. If any two pre-read states repeated on this word,
deleting the intervening symbols would give a shorter success.
[Nine.sharp](../../../Rule30/TrackPairReadNinePacked.lean) proves minimality for
this exact output on all binary streams. Different languages and
optimizations specific to Rule 30 streams remain possible.

## Where the signal comes from

Use the [calendar](../../track_flag/walk/README.md) and the
[one-cell alignment](../single/README.md). Write \(T\) for the
trial date, \(E=P\,2^{16(e+1)}\) for the epoch scale, \(m=6(e+1)+2\delta\)
for the duration, \(F=T+m\), and \(r=-2-2m\). Initially \(x(t)-t=r+3\).
On an enabled trial pause at \(T-3\), reaching ray \(r+2\).
Pause again at \(F+1\) and at intervals of \(E\) thereafter until the
next epoch's initial ray is reached. Disabled trials skip the first pause.

A `00100` centered on a high cannot occur on a single eastward ray.
Both isolated highs in a report therefore require pauses. Three
intervening zeros ensure the two pauses are distinct. The long coasts
after departure cannot be silent for their whole length. The Rule 30
light cone of that silence would contain a known high. This forces the
two markers into the opening and departure of the same valid trial.

The opening high occurs at \(T-2\). Silence from \(T\) through \(F-2\)
forces a blank interval from moving coordinate \(-2m\) through \(-5\)
at \(T\). Two more cells at \(-4,-3\) are blank by the header geometry.
Together these imply the proposed deleted word \(h\) is the initial
queue followed by all symbols appended while deleting \(h\). That
equation certifies termination. Conversely, a true deletion history
has an alignment yielding `0010` from \(T-4\), then \(m-1\) zeros and
`100` ending at \(F+1\). The calendar supplies arbitrarily late trials
in all three alignments.

## Replaying the bits

Run `python -m research track_pair_read_nine`, preferably with `orbit_fast` built.
[Nine.full](../../../Rule30/TrackPairReadNineReplay.lean) justifies retiming the
needed suffix of the Rule 30 orbit to start four ticks before the trial.
The first two rows below evolve every tick in that window. The last row
uses the proved long blank interval and skips idle reader transitions.
None requires evolving to the enormous absolute date from tick zero.

| Single appendant | Input | Label | Samples | Highs | Report relative to \(T\) |
| --- | --- | --- | ---: | ---: | --- |
| `0` | `0` | `10` | 1,996,814 | 2 | +1,996,809 |
| `0` | `1` | `10` | 1,996,814 | 72 | None in this trial |
| `0` | `1` | `110` | 35,143,694 | 2 | +35,143,689 |

Both inputs halt. The second needs to consume a generated `0`, so only
the longer history `10` in the third row is correct for it.

As a control, replace Rule 30 by the plain right shift and retain the
same clock and initial patch. The observed stream is all zero past
a computable cutoff. [Nine.decideShift](../../../Rule30/TrackPairReadNineReplay.lean)
then decides whether any given finite reader ever reports, using a
finite prefix and its eventual state cycle.
