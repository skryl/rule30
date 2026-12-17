# A dormant Queue receiver with an unscheduled arrival

A receiver can execute arbitrarily many complete empty Queue jobs
before another generated head wakes it. Its two input sites are
**t−1 and t** at physical tick t. They follow the same period-101
clock from tick zero until the first arrival. The detector uses
that clock and a flag that remembers whether the first site has
ever differed. It has no counter for the sender distance or the
number of jobs.

Import `Rule30.HiddenTileLarchIdleCode`. The public theorems belong
to `Rule30.HiddenTile.Larch`.

* [forever](../../../Rule30/HiddenTileLarchIdle.lean) gives the unbounded
  run without a transmitter. Every job completes a raw empty move.
* [outcome](../../../Rule30/HiddenTileLarchRelease.lean) gives the source
  and all receiver jobs up to and including the first arrival.
* [decisions](../../../Rule30/HiddenTileLarchAlarm.lean) proves that the
  detector fires at some time iff the source generates a marked
  head, also iff the receiver does so on the arrival job.
* [veto](../../../Rule30/HiddenTileLarchVeto.lean) and
  [vetoQuiet](../../../Rule30/HiddenTileLarchAlarm.lean) distinguish
  the physical dependencies. In a separate replay, flip the
  occupied source writer or its generated child. Either edit
  delays the first arrival and suppresses all positive alarms.
  Ordinary runs have no edits.

## Two sites decide the next job

At every tick, compare the bit at t−1 with bit (8+11t) mod 101
of 863665196630573900275863889223, counting from the low end.
On the first difference alone, report a positive alarm if the
site t is zero. Every previous tick agrees. The expected first
site on the arrival tick is one.

| Condition | Site t−1 | Site t | Bit at t−1 one tick later | Job selected |
| --- | ---: | ---: | ---: | --- |
| Earlier test | 1 | either | 1 | empty move |
| Source miss arrives | 0 | 1 | 1 | empty move |
| Generated head arrives | 0 | 0 | 0 | occupied move |

At each test the next lower site t−2 is zero. The one-tick
column follows directly from Rule 30. The full
[seven-tick lookup](../../../Rule30/HiddenTileLarchPort.lean) takes
the OR of the two sites as its selector. Its two entries are
10, so it sends a one exactly on 00. The two inputs may both
vary without changing the earlier history seen by lower cells.

Every full job uses the same [Cedar](../cedar/README.md)
raw program (1, ε), marked at phase 1. From a receiver test
at tick t add t to **both** coordinates in this table. From
a source at C add C to the site only.

| Tick | Site | Contact |
| ---: | ---: | --- |
| 7 | −7 | value selected |
| 8642 | −7958 | raw writer |
| 8648 | −7960 | start of empty band on zero |
| 8740 | −7865 | generated head on one |

## Distances and times

Set the width w to at least 16629 for repeated full Queue jobs.
The spacing index k is any natural number. Both ordinary source
rows have blank exteriors, and they [differ in one literal
cell](../../../Rule30/HiddenTileLarchSource.lean) at C.

```text
P = 101 · 2^w
n = P(k+1) − 3
C = 22998 + 423n
patch = [−w, C+1]
test(i) = 13010 + P i
first arrival after a write = test(369(k+1))
first arrival after a miss  = test(470(k+1))
```

For fixed w all inputs share the very same initial half-line
through site zero. It also agrees with the
[senderless row](../../../Rule30/HiddenTileLarchIdleCode.lean), whose
right extension instead continues the undisturbed stock.
Two fixed inverse passes prepare that row, for 45 then 12965
ticks. The physical receiver requires no forced boundary.

The source uses the opposite [Elm](../elm/README.md) fronts.
As in [Yew](../yew/README.md), their first differences on
a common moving ray have distinct arrival times. The alignment
above puts both of those times at returns of the dormant plate.
In coordinates moving one site east per tick, each bit changes
by XOR with the OR of its next two higher neighbors. Under the
repeating upper pair each further lower bit can therefore at
most double the period. This gives the sufficient bound P.
The proof covers every intervening test, including the longer
wait after a diagnostic edit.

## Replays and scope

```sh
make hidden_tile_pin preload_fast orbit_fast
python3 -m research hidden_tile_larch --idle
python3 -m research hidden_tile_larch
python3 -m research hidden_tile_larch --selector 0
python3 -m research hidden_tile_larch --veto writer
python3 -m research hidden_tile_larch --veto child
python3 -m unittest discover -s tests -p test_hidden_tile_larch.py
```

The first command after the build checks the full 16629-wide
idle receiver through its first raw miss. P at that width is
astronomical, so later full jobs are covered symbolically.
The other four commands use **w = 2** and check the small
[one-tick gate](../../../Rule30/HiddenTileLarchPulse.lean). They keep
the genuine source and arrival mechanism, dropping the remaining
receiver plate. These cases sample every approach pair from
tick zero and all one-tick gate outputs through first arrival.

| Source | Edit | First arrival | Earlier pulses | Alarm |
| --- | --- | ---: | ---: | --- |
| 1 | none | 162086 | 369 | yes |
| 0 | none | 202890 | 470 | no |
| 1 | writer | 202890 | 470 | no |
| 1 | child | 202890 | 470 | no |

Each small case uses 192625 cells. The source is at 192621.
The receiver moves east at unit speed. Readiness after the
first arrival is open. The unbounded sequence of empty returns
is for the senderless installation. The construction still uses
a fresh singleton at each test and does not carry general
cyclic tag tape between these jobs.
