# Reporting only at selected stationary returns

A boundary flag on the initial tape says whether the current trit
is eligible to report. The guard returns every trit unchanged. A
single detector reports trit 0 on flagged boundaries and remains
silent on all other ticks, including unflagged visits to trit 0.

Import `Rule30.DoubleTapeThreeReportRun` for the finite version and
`Rule30.DoubleTapeThreeReportSignal` for infinite streams. The namespace
is `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report`.

## Equal-duration marks

For guard parameter m, begin each mark with key 1 followed by 3m
copies of key 0. Append three keys chosen by its eligibility flag.

| Flag | Suffix | Effect of complete mark |
|---|---|---|
| Silent | 1, 1, 1 | Identity |
| Reporting | 0, 1, 0 | Identity |

Each suffix undoes the opening key. Both marks take 404(3m + 4)
ticks. The detector is `Safe.alarm (3m+1)`, the contiguous word
for key 1 followed by 3m + 1 zeros and trit 0. Its width is
404(3m + 2) + 2, ending at site −1. The first suffix key rules out
a match at any silent boundary.

Let P be a payload's duration. The two genuine marks around it exclude
a spurious interior match. The earlier mark excludes candidates through
404 × 3m ticks after it. A candidate would itself exclude the next
mark for 404 × (3m + 1) ticks. Thus every interior tick is covered
when P + 1211 ≤ 1212m. With m = 6 this admits all 5758-tick
payloads and uses one 8082-site detector. Each full block then takes
14646 ticks. See `Site.exact`, `exact_time`, `simulation` and `correct`.

## A finite patch on common tails

Any finite prefix of the wrapped stream can end on a reporting
boundary. After its first 3m + 2 keys the compiler supplies the
[special final key](../../../Rule30/DoubleTapeThreeEnd.lean). It sends the
marker east and forever excludes key 0. Every candidate report would
force key 0 exactly 404 ticks later. This excludes all late reports.
`End.exact_time` proves both directions at every tick.

The exterior bound also applies to arbitrary finite prefixes of the
mixed [stationary command library](../three_cycle/README.md).
Write T for the time of the final key. For N payloads ending at a
reporting boundary it is the sum of their full block durations plus
404(3m + 2). Put

```text
k = floor((T+304)/5)
cut = 10T − 101k − 44
```

The patch occupies sites cut through 21. Its western exterior is the
same 101-cell period for every T, instruction list, trit and data word.
The east exterior is blank. To see this, use the row shifted by
10T − 2 at tick 5k + 4. The terminal marker has traveled for at least
304 ticks, so the western stripe is known. The inverse bound
`Finish.rewind` applies to that stripe with phase 25 at the cut
27 − 11(5k + 4). It forces the initial row at all j < cut to equal
stock(j − 10T). The chosen cut puts the same phase at the boundary
for all T. See `End.stock_bound`, `End.encoder` and `End.physical`.

The Python `double_tape_three_report.patch` accepts ordinary trit keys
or stationary payload objects with a duration and lower-tape loader.
The default installs the fixed exterior. With `full=False` it builds
only the causal interval through the last reporting boundary. The
[dual-debit tests](../three_tandem/README.md) compare the packed
inverse to a separate command-by-command inverse and check complete
report words through and beyond the final key.
