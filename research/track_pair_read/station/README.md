# Comparing two fixed columns on the eight-rule queue

On one unedited Rule 30 trajectory, read sites **0 and 1** at each ordinary
tick. The sensors never move. A comparator retains one Boolean. With an
external reference clock, this gives arbitrarily late reports on halting
inputs and no reports on any nonhalting input. The theorem includes both
universal eight-rule compilers and arbitrary finite cyclic tag tables.

The reference is substantial. It supplies a pair of expected bits and
window boundaries, using only the fixed table and the current time.
Generating the bits by direct simulation can take quadratic work in the
clock value. The result is a calibrated test. The autonomous fixed-pattern
criterion in issue 9 remains open.

## Installation and identification

Use the [usual finite patch](../../compass_queue/overview/README.md) with both blank tails.
Move the entire patch west by its preparation time
\(A=P(1+B(w))+1\), where \(P\) is the panel period and \(B\) uses
low-digit-first octal symbols 4 and 6. Translation leaves every live
queue operation intact at the translated site. It changes where the
probes stand relative to the patch.

For a candidate integer \(a\), put \(A=P(1+a)+1\). The predicted site
\(i\) at time \(t\) is site \(i+2A\) of the program header's orbit at
time \(t+A\). This formula uses the same master orbit for every candidate.

[Station.identify](../../../Rule30/TrackPairReadStation.lean) shows that whenever
\(s\ge A\), matching both sites at every tick of \([s,64s)\) singles
out \(a\) among **all** nonnegative integers. No upper bound on the real
input is needed.

1. The leftmost high at time \(t\) is exactly \(-3A-t\). By the finite
   edge bound there is a high at site 0 between \(s\) and \(19s\).
2. For a competitor of age \(C\), nothing east of \(P-C+t\) can be high.
   Matching that one high forces \(C\le20s\).
3. Two adjacent temporal traces recover a western triangle by the identity
   \(L=C_{\rm next}\oplus(C\lor R)\). The window reaches both left edges
   on the row at time \(s\). Unequal edges would make one trace predict
   both a high and a low at the same site. Thus the ages are equal.

## The clock and its limits

Window \(e\) starts at \(s=2P\,64^e\). Read the binary digits of \(e+1\)
low end first, omitting the high delimiter. Drop leading zeros and the
first one to obtain a proposed deletion history \(h\). Each finite word
recurs arbitrarily late. Compute the concatenated output \(v\) of that
proposal using the program's cyclic rule table. Disable the window if
the output is longer than the proposal, or if the following key is negative.

\[
  a=B(h)-8^{|h|-|v|}B(v).
\]

The [clock proof](../../../Rule30/TrackPairReadStationClock.lean) bounds the
candidate age by the window start. At the first tick reset the comparator,
then retain the conjunction of all comparisons, including the first and
last tick. Report only on a full match at the final tick. A disabled
window always fails.

By [Station.success](../../../Rule30/TrackPairReadStationRead.lean) a report is
equivalent to \(h=w\,v\), the exact [queue trial](../overview/README.md).
[Station.tail, cm2 and twinCM](../../../Rule30/TrackPairReadStationResult.lean)
prove both directions after every cutoff. No timing or address in the
clock is chosen in response to the observations. The reference generator
does perform a history search and simulate a header. One Boolean measures
the comparator alone. In particular this theorem supplies no low-cost
formula for the expected bits.

## Direct check

Run the following command from the repository root.

```sh
python -m unittest -v tests.python.track_pair_read.test_track_pair_read_station
```

For a single empty appendant, the period is 32. The test follows every
tick through 4,095 and generates the reference independently. Empty input
reports at 4,095. Input `1` fails this first trial because the proposal
was empty, although the real queue halts on its next step. The single
appendant `1` with input `1` is an infinite loop and gives no report.
Finite replays check implementation details. The nonhalting guarantee
comes from the Lean theorem.
