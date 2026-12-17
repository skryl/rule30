# A one-period switch with one speed for all ballots

[Interval](../../../Rule30/QueueDialIntervalResult.lean) gives every nonempty
even-width [Portal](../portal/README.md) ballot **one common physical
clock period**, one gate tick T and one gate site J. It works with
any compiled two-counter program and initial configuration. A stationary
listener watches for five consecutive zeros at site 73 from startup.

* Odd weight discards the continuation, drains and reports.
* Even weight restores the exact two-counter computation on the same
  orbit. The station stays silent forever, including if that computation
  later halts.

The raw sample inside the generated command physically supplies the
late bit. At fixed period, T and J, the [data family](../../../Rule30/QueueDialIntervalData.lean)
has **2ⁿ different early dates on each branch**. Even across opposite
branches the dates never coincide.

## One ordinary strobe changes the decision

Write the labels as a leading bit b followed by u. With u fixed,
toggling b leaves the initial bit at J−T unchanged. The **whole moving
half-line starting there** in the b=1 installation equals the same
half-line in the b=0 installation after one clock period. The moving
frame subtracts that period from the physical coordinates. At T the
two gates have identical western halves and opposite input bits.

The [compiled theorem](../../../Rule30/QueueDialIntervalCompiled.lean) proves
these relations on ordinary Rule 30 rows. The two western adapters
at initialization can differ. No single initial-cell claim is made.

## Two bisections

Load an eastern rail with the literal table followed by the full
initial X word with the leading **label** cleared. The tape whose
commands are executed uses the actual label b. Let R be the reference
period, k the generated command rank and D = 2^(k+1). On the
reference clock, f(i) reads the moving tap of rank k+1 after i
periods. Then f(i+D) is the complement of f(i).

[Search](../../../Rule30/QueueDialIntervalSearch.lean) finds an index A with
`f(A) f(A+1) f(A+2) = 110`. First bisect the waveform XORed with
alternating parity, obtaining equal adjacent values of f. Shift by D
if necessary to make both high. Now bisect the predicate that an
adjacent pair fails to be `11`. Its first bracket ends D steps
later on a low pair. The final bracket has neighboring tests
`11` and `10`. Neither bisection assumes monotonicity or uses b.

## Actual times

Let c count ones in u, E be the age of the actual initial X tape,
S be twice the bound U in Portal, and B be the binary code of the
actual generated tape at k. Measure time in periods R.

```
initial reference phase   A + Dc + b
preliminary delay         E + Dc
early date                2^k (2B + 6 + 4Sk + 2c)
common capture            2D S(k+1) + 1
```

[Early](../../../Rule30/QueueDialIntervalEarly.lean) verifies the raw voltage
exactly 2^k periods after launch. Both the early date and the common
capture are [strictly inside](../../../Rule30/QueueDialIntervalWindow.lean)
the same live command. At both dates the physical voltage is low
exactly on odd ballots. The early formula verifies the result. The
installer never requires B.

For n arbitrary data bits x take labels `b0` followed by the
[Herald blocks](../herald/README.md) of x. The generated head
recovers b and the surviving suffix recovers x. At constant c the
early date determines the tape, proving distinctness across all
2^(n+1) alternatives.

## Boundaries of the result

The leading switch needs just one extra reference period.
The remaining labels still contribute one half-turn per high,
which encodes their parity in the phase. The adapter still targets
a known rank and appointment. Normal execution needs no intervention.
A diagnostic flip at the early date reverses the late bit. A separate
late edit selects the site-zero receiver verdict. The early edit can
also disturb the western adapter, so the two tests cannot be composed
without another argument.

## Checks

```sh
lake build Rule30.QueueDialIntervalResult
python3 -m research queue_dial_interval
python3 -m unittest discover -s tests -p test_queue_dial_interval.py
```

For payload `01` and marker `1` the raw source replay found 16
different early dates at rank 18,920. All share period 2^4944 and
one 1,372,082-bit appointment. The reduced native demonstration
uses a period-one rail and the actual Canal adapter, without a full
Track header. It tests both labels and both tail parities through
the first possible alarm. Lean proves the full construction.
