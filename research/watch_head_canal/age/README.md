# What a common Queue clock can decide

A natural Queue command boundary has elapsed strobe count `u`
satisfying `launch(0,w)+u = launch(3k,v)` after `k` commands.
In this equation `w` is the original tape and `v` is the current
tape. An ordinary clock of period `P` reaches that boundary at tick
`P*u`.

## Recovering the past

Read the octal digits of `u` from the least significant end. The
first even digit is at index `k`. Each preceding digit 1 denotes a
consumed original one, 3 denotes a consumed original zero, and 7
means the original tape had already run out. The first even digit
is 6 exactly when the current head is a generated one. These are necessary
conditions on actual command boundaries. A syntactically valid digit
sequence alone does not certify a boundary.

Thus two command boundaries at the same elapsed time and period
have the same command index and consumed original prefix. For a
fixed program, if that prefix produced any nonempty append, input
lengths also agree. If one head has already been generated and the
queue is nonempty, the two original words coincide. In particular a
generated positive cannot share its natural boundary tick with a
negative boundary for that table and period. This restriction allows
different boundary ticks, delayed fixed alarms and alternative clocks.

## A matching family with arbitrarily many earlier writes

For program `("0","1")` and marked phase 1, take `(10)^k 1 b` for
`k ≥ 1`. There are `k` prior misses at the marked phase and `k+1`
nonempty appends before inspecting `b`. Every earlier command and
the current inspection have identical times on both branches. With
`b=1` the selected command is the first mark. With `b=0` the remaining
tape consists of zeros and detection is permanently absent.

More generally, fix any program and any prefix of length at least two
ending just before the selected candidate. Leave the candidate bit
open and fix a following suffix. The Latch installation has a common
slot, start position, width and periodic exterior. At the inspection
tick the two *entire infinite rows* differ only at the active tap. Either
trajectory can be switched to the other at that one cell. A high tap
launches the stationary alarm and a low tap rejects forever.

The initial finite inverse strip below the moving tap can depend on
the candidate. The earlier clocks agree, and the western cells coincide
at inspection. This is a prepared single inspection. The
[Priority](../priority/README.md) family instead has a constant
initial spacer and two candidate positions, with no nonempty earlier
append before the first mark.

## Verification

```sh
python -m research watch_head_canal_age 2
python -m unittest discover -s tests -p test_watch_head_canal_age.py
```

At `k=2` the two runs reach the fifth command boundary at strobe count
76551769. Its octal digits are `444013131`. The script checks the clock
arithmetic independently. The live receiver and full-row comparisons
are proved in Lean.

Import `Rule30.WatchHeadCanalAgeDigits`. In the Canal.Age namespace,
`priorDigit`, `firstEven`, `liveDigit`, `rigid`, `fixedLength`, `generatedMark` and
`fixedCandidate` give the timing obstruction. `Pair.earlier`,
`Pair.live`, `Pair.qualified`, `Pair.initial`, `Pair.oneCell`,
`Writes.trace` and `Writes.result` give the constructive side.
