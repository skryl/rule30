# One fixed sensor calendar, with or without a shared western tape

[Chord.universal](../../../Rule30/DoubleRelayBobbinTrackPostReaderChordResult.lean)
places the [five-rule source](../../penta/tempo/README.md) and a repeating receiver
on a single Rule 30 orbit for each two-counter program and starting
state. All jobs can have **identical initial data west of site 38**.
The literal five-rule header and input start at site 38. The far east
is blank.

Choose a stage n and any retry m from 0 through n. Read one bit at site
15 at the prescribed tick D(n,m). The schedule has no argument for
the program, the initial word, the assignment of programs to stages,
the private launch time or the previous result. The same probes work
even if every assignment changes.

Two choices of installation give different advantages.

* In the shared construction, read stages assigned to your job by
  the fixed enumeration below. All assigned readings are zero on a
  nonterminating job. On a terminating job they are one from some trial
  onward. Keep any unbounded set of trials, taking just one retry from
  each. A high is still equivalent to termination, even beyond an
  arbitrary cutoff.
* With a dedicated western tape, all sufficiently late stages serve
  the same job. Every probe from some stage on is high for termination
  and low otherwise. The clocks for these two constructions are identical.

**This still needs an aperiodic, prepared western tape and an external
observer.** In particular, the shared installation gives no verdict
for this input at another job's stages. Neither installation classifies
the unobserved ticks. The public calendar omits the private timing
information disclosed in [Reader](../post_reader/README.md).
The compiler still uses that information when constructing the west.

## Why a fixed calendar works

The [plan](../../../Rule30/DoubleRelayBobbinTrackPostReaderChordPlan.lean) starts
with S = 0. Let C(n) be n plus the length of the fallback payload, the
empty program with both counters and program counter zero. In stage n
use the Pulse slot S + 1000 + C(n), even if the actual word is shorter.
A request exceeding the capacity is replaced by the fallback.

Let i be the slot's binary command number. Add the length of the encoded
table, its maximum appendant length and 100 to i to obtain a
[Bell](../post_bell/README.md) round r. Take

    D(n,m) = Bell.probe(r,m)
    next S = Bell.stop(r).

These extremely sparse dates give a convenient upper bound. The
[bound proof](../../../Rule30/DoubleRelayBobbinTrackPostReaderChordCap.lean)
uses the advancing marker to bound tap depth and Team A's
[Chorus](../../../Rule30/PentaChorusBound.lean) estimate for the queue length.
The [alignment](../../../Rule30/DoubleRelayBobbinTrackPostReaderChordAlign.lean)
adds at most 21,294 whole retries at the moving tap. All landings are
482 modulo 85,180. The station supplies a reliable bit at 15 every
85,180 ticks starting at landing.

On the shared tape, trial k for job a with payload length m is at stage
`key(m+k,pack(a))`. This ensures the job fits. These indices depend
on the job and k alone. The [common limit](../../../Rule30/DoubleRelayBobbinTrackPostReaderChordLimit.lean)
preserves every finite earlier history at sites −884 and eastward
simultaneously on every eastern continuation. [Clock](../../../Rule30/DoubleRelayBobbinTrackPostReaderChordClock.lean)
shows that the received symbol was appended at an earlier command
whose high is also present on the final orbit. Flipping the raw launch
cell complements every designated reading of that stage. Flipping
the permit clears them.

## A short physical replay

The small test uses a two-rule Quiet source with appendants 101 and
001. The fourth head is a generated symbol. Both inputs are tested
with both launch geometries. The observer always checks site 15 at
ticks **170,842 and 256,022**.

| Input | Current queue | Launch tick and site | Receipt at 164 | Readings | With launch flip |
|---|---|---|---:|---|---|
| 010 | 001 | 20,820 at 165 | 85,180 | 00 | 11 |
| 110 | 101001 | 20,820 at 165 | 85,180 | 11 | 00 |
| 010 | 001 | 41,640 at 166 | 170,360 | 00 | 11 |
| 110 | 101001 | 41,640 at 166 | 170,360 | 11 | 00 |

The replay supplies eleven station slots so even the first flight
lasts through the last probe. The four rows are prepared independently.
The shared infinite tape and universal calendar are Lean results.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostReaderChordResult
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_post_reader_chord
python -m unittest discover -s tests -p test_double_relay_bobbin_track_post_reader_chord.py
```
