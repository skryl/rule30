# Recovering a halting input from one Rule 30 column

Keep only the successive bits at site 2 of the [Watch
machine](../watch_column/README.md). Compare each sample with
the sample eleven ticks ago. For an ordinary compact installation
the first difference is a high turning low. From that single
date we can recover **both starting counters**. All nonhalting
inputs produce one identical infinite sequence, the repetition
of `01111011111`.

[Window.traces](../../../Rule30/DoubleRelayWatchBeat.lean) proves the exact
classification for arbitrary natural X and Y. Two traces agree
at all times if and only if the inputs agree or both executions
run forever. This uses the [Flare heartbeat](../../../Rule30/CompassQueueFlareHeartbeat.lean)
on the actual initial row. The observer needs eleven stored bits
to compare lagged samples. Recovering the input also needs the
elapsed time since tick zero.

## Inverting the time

In this program, halting implies X = 0 and Y even. The canonical
width is then one, giving a release tick T = Y + 14. The receiver
index N and the end t of the first two successive zeros satisfy

```
N = 10 + 8T − 11 floor((2T+2)/3)
t = T + 54 + 26N
```

Write T = 3k + r. The three possibilities have distinct residues.

| r | t | t mod 55 |
|---|---|---|
| 0 | 55k + 314 | 39 |
| 1 | 55k + 237 | 17 |
| 2 | 55k + 160 | 50 |

The residue gives r, then subtraction and division recover k.
Reject a negative or odd Y. The first disagreement ends the
temporal pair at tick t. The three cells on sites 1–3 were all
zero at t−1. For example, `python3 -m research double_relay_watch_beat 0 2`
finds `111110111100` at ticks 501–512 and recovers (0,2).
Dates need not increase with Y. The inverse applies only to a first
disagreement on the ordinary compact installation.

## Starting late and following writes

[Window.Rhythm.after](../../../Rule30/DoubleRelayWatchBeatLate.lean) lets a
receiver begin at any tick with at least eleven ticks left before
the scheduled report. No phase information is required. The more
general `beatLate` also allows a larger capacity than the input
uses, with a shifted initial phase.

The [feedback machine](../wire/README.md) repeatedly rewrites Y.
[At.missing and At.forcedMissing](../../../Rule30/DoubleRelayWireBeat.lean)
prove the first disagreement criterion on its remaining data,
including after reversing a freshly written sign. The changes of
capacity, program or data can change the date. The inverse above
makes no claim for those configurations. These are fixed programs.
Compiling arbitrary two-counter instructions remains open.
