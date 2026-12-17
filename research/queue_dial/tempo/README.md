# Exact command dates for both firing and silent Track trials

[Tempo](../../../Rule30/QueueDialTempoResult.lean) gives a single stationary
receiver coupled to a generated Track head on all four branches of
[Duplex](../duplex/README.md). The sender uses a new command schedule.
The receiver still watches only cell zero for the vertical word
`010` from the beginning of the ordinary Rule 30 orbit.

The payload is `00110`. Choose any word of length `n = 17 · 2^m` whose
letters at indices divisible by `2^m`, starting at zero, spell
`0010001000 a 000 b 00`. All other letters are free. The trial is at
rank `j = 40n + 566` after the input has been consumed.

| ab | Actual tape length at j | Actual head | Future | Cell zero |
|---|---:|---:|---|---|
| 00 | 54 | 0 | Four-sweep cycle | Silent forever |
| 01 | 10 | 1 | Empty at j + 10 | Reports |
| 10 | 10 | 1 | Empty at j + 10 | Reports |
| 11 | 42 | 0 | Two-sweep cycle | Silent forever |

## One retiming for all tables

The [clock](../../../Rule30/QueueDialTempoAge.lean) keeps the initial age E,
the literal table and the input. At rank k on tape v, let B be the
bijective binary value of v. Use the strobe date

```
stamp(k,v) = 2^k · (2B + 5 + 4C)
```

C is zero at initialization. At all later commands use the following
rule with `p = 4509105842814978`.

| Condition | C |
|---|---:|
| High or empty | 2p |
| Low and at most 47 letters | p |
| Low and at least 48 letters | p + 1 |

Every correction is an integer number of head-tap periods. The
new wait adds `2^(k+2) · (2 C_next − C_now)` to the original wait.
This is nonnegative because the next charge is at least p and
the current charge is at most 2p. [Parsing](../../../Rule30/QueueDialTempoParse.lean)
uses 56 extra bits of band and still uniquely recovers the entire tape
and rank. [Action](../../../Rule30/QueueDialTempoAction.lean) fetches the
production from the installed table. [Run](../../../Rule30/QueueDialTempoRun.lean)
and [Route](../../../Rule30/QueueDialTempoRoute.lean) prove that the physical
transition relation reaches exactly the new command dates and stops
at the first empty tape. These results hold for arbitrary binary
cyclic tag tables. Verifying a route uses the moving band. The
stationary observer never performs that verification.

## Placing the receiver

For the four branches above, the [balance identity](../../../Rule30/QueueDialTempoBalance.lean)
makes the two changes to the timing independent. Let `d = 18027592649015298`.
The ordinary trial tick T is the table period times

```
2^j · (18045254093506580 + d · (1−a) + d · (1−b)) − E
```

The two inputs enter separately. The installer neither compares them
nor executes the queue. [Port](../../../Rule30/QueueDialTempoPort.lean) proves
that each trial samples the actual command voltage, exactly `2^j`
strobes after the launch on this schedule. This includes both
long-tape cases. The raw cell at `19 + 104 T` determines whether
the first report occurs at tick `209 T + 43` or the receiver stays
silent forever. A diagnostic flip of that one cell reverses the
outcome. Ordinary execution needs no intervention.

The timing rule was chosen to balance this family's four tape values.
The fixed-site equivalence uses a predetermined rank and input-dependent
placement. The general problem of recognizing an unforeseen launch
in an arbitrary compiled execution remains open.

```sh
lake build Rule30.QueueDialTempoResult
python3 -m research queue_dial_tempo
python3 -m unittest discover -s tests -p test_queue_dial_tempo.py
```

Python independently checks the strobe arithmetic command by command.
Native Rule 30 replay checks the receiver and both diagnostic directions
at reduced flight length. Lean covers the full orbit.
