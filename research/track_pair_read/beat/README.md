# A deadline for the next report

The [nine-state reader](../nine/README.md) can start with empty
memory at **any** tick on the prescribed path. On both universal
eight-rule cyclic tag encodings, that reader eventually reports exactly
when the source two-counter machine halts. A nonterminating run has no
report, including for readers that missed the start.

There is a stronger guarantee once one report has been seen. Suppose
that report was at tick \(t\). Choose any later cutoff \(c\ge t\).
There is a single tick \(s\) satisfying

\[
                   c<s\le t\,c
\]

at which **every reader switched on by \(c\)** reports, provided it
continues taking samples through \(s\). In particular a fresh reader at
\(t\) will hear a report by \(t^2\). No program, history, alignment or
memory from an earlier reader enters this deadline.

[fixedBeat, twinBeat, fixedLate and twinLate](../../../Rule30/TrackPairReadNineBeatResult.lean)
give the universal results. [heardTrue](../../../Rule30/TrackPairReadNineBeat.lean)
applies even when the earlier report was itself made by a late listener.
The clock still needs the absolute tick. The reader receives just the raw
bit at that address. A listener joining late does not reset the clock.

This is a bound on **repetition**. It gives no deadline for the first
report, no way to certify nontermination after waiting a finite time,
and no stationary alarm. Even the first few trial dates can be enormous.

## How the repeats fit

Use the original [walk calendar](../../track_flag/walk/README.md). Every original
appointment stays in place. For a binary label \(z\) of length \(n\),
let \(x\) be its value with the first bit least significant. Its original
epoch is \(b=16(P+1)2^{3n}(2^n+x)\), a multiple of 16. The new slots
for alignment \(i\in\{0,1,2\}\) are

\[
 e_k=16\cdot 2^n\big(2(x+2^n k)+1\big)+5+i,\qquad k\ge 0.
\]

Use a slot only when \(e_k\ge b\). The clock recovers \(n\) from the
number of trailing zeros in \(\lfloor e_k/16\rfloor\), then recovers
the \(n\) bits of \(x\) just above the lowest one bit. A zero quotient
uses length zero. All three alignments are tried on separate epochs.
The clock knows neither the input word nor whether any trial succeeds.

For one alignment the gap is \(D=32\cdot4^n\) epochs. The first slot
is less than \(D\), and \(D^2\le32b\) by
[Walk.economical](../../../Rule30/TrackFlagWalkTicket.lean). Every genuine
report supplies a winning label. At least one of the three alignments
works for all its future enabled slots, by
[progression](../../../Rule30/TrackPairReadNineProgression.lean). This uses a
shared suffix of the three-tick predecessor of a matching row.

Write \(E_e=P\,65536^{e+1}\), \(m_e=6(e+1)+2i\), and \(B(w)\) for the
octal encoding of the initial queue. For the successful alignment
the report dates satisfy the exact identity

\[
 s_k+P(B(w)+1)=3E_{e_k}+m_{e_k}+1.
\]

The term \(E_{e_k}\) grows by a factor \(65536^D\) per repeat, while
\(m_{e_k}\) grows by exactly \(6D\). These are guaranteed reports.
Other labels or alignments can report earlier.

## Why the deadline follows

If the current cutoff is in epoch \(j\), the next selected slot
lies in \(j+1,\ldots,j+D\). Its opening follows the cutoff and its
report is no later than \(5\cdot65536^D c\). A complete pair of
markers is enough for a cold reader, by
[lateAccepts](../../../Rule30/TrackPairReadNineLate.lean).

The earlier report at \(t\) was at or after the edge of some epoch
\(e\ge b\). Thus \(5\cdot65536^D\le t\) and
\(D^2\le2\lfloor\log_2 t\rfloor\).
[predictable](../../../Rule30/TrackPairReadNineBeat.lean) proves both bounds,
so the sharper factor often improves on \(t\) substantially.

## Reproduce a short physical window

Run `python -m unittest tests.python.track_pair_read.test_track_pair_read_nine.NineTest.test_heartbeat_windows`.
The single appendant `0` gives \(P=64\). The empty label has
\(b=1040\) and \(D=32\). Its first active triple is 1045, 1046, 1047.
The three four-bit openings on the empty input are `1110`, `0010`,
`1010`. The middle alignment reports. The test checks three successive
triples against both the empty input and the nonmatching input `1`.
It evolves every Rule 30 tick in all 18 windows using the proved
[suffix retiming](../../../Rule30/TrackPairReadNineReplay.lean) and compares
the successful windows with an independent run-length calculation.
The comparison input halts on a different deletion history.
