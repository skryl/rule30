# The whole Queue head from one westbound column

One laboratory site during each trial distinguishes **empty, zero and
one** on the existing [Queue](../../compass_queue/overview/README.md) row. Wait for its first
high and make at most two more observations at that site. A second
version avoids clock comparison and recognizes three short patterns on
one or two columns. Both versions work at every tape length and command
number, including arbitrarily long after the queue empties.

[Column.universal](../../../Rule30/DoubleRelayBobbinTrackRetryColumnReader.lean)
uses these observations to drive **both** passes of a chronological
reader. A short header read supplies the clock and table. The first pass
finds the input length. The next pass follows actual appends, with each
new appointment determined by earlier observations. The observer supplies
the locations, the appointment schedule and the address arithmetic.
The sites stay fixed within a trial and change between trials. A
stationary autonomous detector remains open.

For the same fixed eight-rule table as the
[original reader](../retry/README.md), any unbounded set
of serviced command indices contains a positive observation after every
cutoff iff the encoded two-counter machine halts. Either mode may be
chosen at each visit. The schedule allows arbitrarily many skipped
periods before each trial. The row contains no trial schedule.

## An actual generated zero

Take the one-rule program that appends `0`, with input `1`. The first
command consumes the one and writes a zero. Here are all the physical
appointments through the first reported empty, with the default plan.

| Pass | Index | Nominal opening | Release | Site | First high | Later samples, tick and bit | Verdict |
|---|---:|---:|---:|---:|---:|---|---|
| Length | 0 | 0 | 960 | 952 | 966 | 968 high | 1 |
| Length | 1 | 64 | 7744 | 7730 | 7756 | 7757 high, 7759 low | End of input |
| Execution | 0 | 0 | 16320 | 16312 | 16326 | 16328 high | 1 |
| Execution | 1 | 2112 | 34368 | 34354 | 34380 | 34381 high, 34383 high | 0 |
| Execution | 2 | 3648 | 130624 | 130606 | 130640 | 130642 low, 130643 low | Empty |

The second length appointment and second execution appointment differ
because only the execution pass accounts for the selected rule. The
first pass retains just the input length and the previous deadline.

## Which two comparisons suffice

Use the [westbound release](../retry_west/README.md)
of a command at address j = 3n. Write T for release time, S = T − 2 for
the source site, D₁ and D₂ for distances from the source to taps j+1
and j+2. Let d = floor((D₁−1)/2). The column S−d stays dark for d ticks
and first goes high at T+d. Arming anywhere from T through T+d works.

At offsets **D₁−2d** and **D₂−2d** from that high, compare against the
same column of the bare panel clock. This clock is computed from the
short header. It uses no second site in the running experiment.
A first mismatch reports one. A first match and second mismatch report
zero. Two matches report empty. The first offset is always 1 or 2.
The second is larger by the gap D₂−D₁.

The proof uses the exact rightmost difference. At release a high head
first differs from the clock at distance D₁, a low head at D₂, while
empty still agrees through D₂. Rule 30 moves the rightmost difference
one site east per tick. Thus at S−d the first disagreement occurs after
D₁−d or D₂−d ticks, respectively.
[Column.sharp](../../../Rule30/DoubleRelayBobbinTrackRetryColumnListen.lean)
proves **every** earlier observation at this site is identical on empty
and any low-headed tape with the same release. In fact the result holds
for any d from zero through floor((D₁−1)/2).

For example, at command 1 in the one-rule program appending `1`, inputs
`0`, `00` and `01` all have opening tick 192. Release copy 5 at tick
48832. At site 48822 all first go high at 48840. The first comparison
at 48841 is low only on `01`. A second comparison at 48843 is high on
`0` and low on `00`. The unobserved intervening tick is unnecessary.

## Short patterns without a reference clock

Place independent classifiers at S−floor((Dᵢ−1)/2) for i = 1,2. Each
ignores initial zeros, then identifies `10`, `110` or `111`. At different
sites, the first classifier has priority. A result other than `110`
there means a high head. Otherwise a second `110` means empty and
either other result means low.

When D₁ is odd and D₂ = D₁+1 the classifiers **coincide**. On this one
site the complete dictionary is `10` high, `111` low and `110` empty.
For the cyclic rule table (ε, `1`) at command 1 with leading zero,
D₁ = 27 and D₂ = 28. At release 31488 site 31473 is dark for 13
ticks. Starting at 31501 inputs `0`, `00`, `01` give exactly `110`,
`111`, `10`.

[Column.signal_of](../../../Rule30/DoubleRelayBobbinTrackRetryColumnBadge.lean)
explains the pattern. If the source is high and the intervening 2d
cells are blank, call the next two cells to the west a and b. At the
first high on S−d the next sample is the complement of a. When a is
low, the third sample is b. No further cells can alter the result.
[Column.observe](../../../Rule30/DoubleRelayBobbinTrackRetryColumnPair.lean)
combines the two positions for arbitrary tap spacing.

## Time order and a causal control

With previous deadline C, panel period P, and command address j, set
U = P · 2^j. Skip any number m of extra periods. The trial uses

    k = floor(C/(8U)) + m
    T = nominal + U · (16 · 2^power · (k+1) − 1)
    next deadline = T + D₂ + 2

Here power is any nonnegative integer. [Column.ordered](../../../Rule30/DoubleRelayBobbinTrackRetryColumnClock.lean)
proves C + 8Um < T. [Column.local_read](../../../Rule30/DoubleRelayBobbinTrackRetryColumnLocal.lean)
proves on arbitrary rows that only the designated column or columns
between arming and deadline affect this verdict.
[Column.separated](../../../Rule30/DoubleRelayBobbinTrackRetryColumnScan.lean)
and the turnaround proof include the transition to the execution pass.

[Column.causal](../../../Rule30/DoubleRelayBobbinTrackRetryColumnVeto.lean)
gives a diagnostic on every positive appointment. At time
V = nominal + U · (3 + 8(k+1)), clear just the generated high at
V−2−D₂. This happens strictly after the previous deadline and before
release. Both actual classifiers now read a live zero. The unedited
observation is empty. The same intervention changes every later retry
from that opening with the original schedule. It is only a test of
causal dependence.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryColumnVeto
python3 -m research double_relay_bobbin_track_retry_column
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_retry_column.py
```

[The replay](double_relay_bobbin_track_retry_column.py) takes an
ordinary Queue observer, reads the header once, and records every
consulted laboratory point. [The tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_retry_column.py)
include a full light-cone comparison, a real eight-phase example without
calibration, live and exhausted controls, and repeated veto trials.
The universal table itself is covered symbolically by Lean.
