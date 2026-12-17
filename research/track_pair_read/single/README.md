# One moving cell and a 39-state reader

On both universal eight-rule cyclic tag tables a single bit from each
ordinary Rule 30 row suffices. The detector gets no time, address, phase,
queue contents or displacement. The sampled position either stays put or
moves one cell east. For **every** initial program and counter state,
the detector reports at arbitrarily late times if the program halts.
It never reports, even during startup, if the program runs forever.

[Single.fixed and Single.twin](../../../Rule30/TrackPairReadSingleClock.lean)
prove these equivalences in Lean. The two-counter source is compiled to
a single finite patch with zero tails. No intervention follows. The
position is an externally calculated function of time for each fixed
interpreter. It schedules proposals for complete deletion histories.
This qualification matters when interpreting the computational power
of the construction. A stationary, autonomous detector on this orbit
remains open.

## What the reader sees

The regular expression is `001(?:00){16,}100`. Two isolated
ones have at least 32 intervening zeros, an even number, plus two zeros
on each outside edge. The report is on the last zero. Matches can overlap.

* Three cold states count up to two leading zeros.
* After a suitable one, 34 live states count intervening zeros up to 32 and
  retain parity after that.
* A second one at the right spacing starts two pending states. Two zeros
  confirm the report and leave the reader ready for overlapping matches.

[Reader.transition](../../../Rule30/TrackPairReadSingleState.lean) and
[Reader.atTick](../../../Rule30/TrackPairReadSingleReader.lean) prove this
description on **every** bit stream. No future bit is needed.

## How the position is chosen

Fix the table, with header period \(P\). Use the
[three-cell calendar](../../track_flag/walk/README.md) to select an epoch \(e\),
whether a proposal is enabled, and the date \(T\). For a valid trial
let \(h\) be its proposed deleted symbols and \(v\) the concatenation
of what those symbols append, advancing the program phase each time.
The clock knows neither the starting word \(w\) nor the results of
previous trials. Its date aligns the two phases exactly when
\(h=w\,v\). The [history equation](../overview/README.md) characterizes
finite termination, including inputs longer than the trial.

Let \(\delta\) be the alignment of a [repeat slot](../beat/README.md)
or, for a regular slot, the number of bits trimmed from its label modulo
three. Set \(m=6(e+1)+2\delta\), \(r=-2-2m\), and \(F=T+m\). Coordinates
below are relative to \(t\). Start the epoch on ray \(r\). On a valid
trial, pause in absolute space at \(T-3\), giving ray \(r-1\). Keep that
ray through \(F+1\). Pause once per tick starting at \(F+2\) until
reaching the next epoch's ray. An invalid trial skips the opening pause.

The exact [address](../../../Rule30/TrackPairReadSingleClock.lean) has
\(14\le t-x(t)\le36+\lfloor\log_2 t\rfloor\) for positive \(t\).
Once a moving ray has been left it is never revisited. The packed
proposal calculation uses a constant number of operations for a fixed
table when clock-sized multiplication, division, bit length, variable
shifts and Boolean operations have unit cost. Bit complexity and Python
runtime increase with the timestamp.

## Why there are no false reports

[Single.forbidden](../../../Rule30/TrackPairReadSingleKey.lean) checks the
nine-bit light cone of a `00100` temporal marker on an eastward ray.
It cannot occur on a constant ray. Each marker needs a pause. Their
separation rules out two markers in one cluster of pauses. On a long
coast, silence on a ray for \(n+1\) ticks forces a blank interval of
\(2n+1\) cells in its first row. That interval would include a permanent
high if a pair crossed epochs.

Consequently the first marker comes from the opening pause and the
second from the departure. A forced high at moving coordinate −1 two
ticks before \(T\) places the first marker at \(T-2\). Odd separation of
the centers then requires silence through \(F\). The same blank-interval
argument proves the proposed history matches the input. In fact the
closing high occurs at exactly \(F+1\).
[Single.exact](../../../Rule30/TrackPairReadSingleSound.lean) formalizes the
argument. [Single.shorter](../../../Rule30/TrackPairReadSingleClear.lean) also
shows that silence during \(T,\ldots,F-1\) suffices for a valid trial.

## Why halting gives repeated reports

On a matching trial the relevant suffix at \(T-1\) is the raw header.
At \(T-2\) the western interval is all ones. One tick earlier there is
a period-three alignment. The three choices of \(\delta\) guarantee a
suitable opening `00100`, and each alignment can be scheduled
arbitrarily late. The leading four cells of the western front alternate
between `1101` and `1100`. This supplies the closing `100` after the long
silence. See the [opening](../../../Rule30/TrackPairReadSingleOpen.lean),
[closing](../../../Rule30/TrackPairReadSingleClose.lean) and
[recurrence](../../../Rule30/TrackPairReadSingleResult.lean) proofs.

As a control, replace Rule 30 by a right shift and keep the input, path
and reader unchanged. After a computable cutoff every sample is zero.
[Single.separates](../../../Rule30/TrackPairReadSingleShift.lean) proves that
the recurring Rule 30 reports on halting inputs outlast this control.

## Exact window replays

Run the tests and the compressed examples with

```sh
make orbit_fast
python -m unittest -v tests.python.track_pair_read.test_track_pair_read_single
python -m research track_pair_read_single
```

The absolute trial dates are enormous. The [replay theorem](../../../Rule30/TrackPairReadSingleReplay.lean)
justifies replacing a suffix by an equal phase and reconstructing its
earlier ticks from the blank eastern tail. The direct replay evolves
every intervening row from \(T-4\) to \(F+3\), starting a local reader
before the first marker. The all-time theorem separately proves the
result for a reader running continuously from tick zero.

For the one-rule table with appendant `0`, the label `10` proposes
the single deletion `0`. Both inputs below eventually halt. Only the
first matches this proposal.

| Input | Ordinary samples | High samples | Report relative to \(T\) |
|---|---:|---:|---:|
| `0` | 1,996,816 | 2 | 1,996,811 |
| `1` | 1,996,816 | 64 | None |

Reproduce these longer runs with

```python
from research.general.rule30.rule30 import Program
from research.track_pair_read.single.track_pair_read_single import replay

for word in ("0", "1"):
    backend, bits, hits = replay(Program(("0",)), word, "10")
    print(word, backend, len(bits), bits.count("1"), hits)
```

On input `1` the actual queue goes from `1` to `0` to empty. The
second deletion consumes a generated symbol. The compressed replay
for label `110` gives `0010`, then 35,143,689 zeros, then `100`. It
reports at \(T+35{,}143{,}691\). This shortcut skips identical inverse
column states, the blank run and repeated western edge states. It uses
the known phase only to prepare a test case. It does not feed the word
or the proposed history to the detector.
