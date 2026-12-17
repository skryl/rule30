# Two physical reports from one Siren sender

The [Encore](../encore/README.md) sender also works with an
83-cell patch and the standard [Duet](../../compass_queue/flare_retry_duet/README.md)
steering front. Watch the same word `0100101010110010101` on sites
2,162 through 2,180 at **every** tick. A positive direct run reports
twice. The natural miss reports once, after the second write. Neither
needs an external reset, a command reader or a western inverse.

| Run | First physical write at 358 | Copy at 5,774 | Detector ticks |
| --- | --- | --- | --- |
| Direct, input 1 | 0110 | 0110 | 3,360 and 22,439 |
| Miss, input 1 | 1010 | 0110 | 21,436 |
| Either control, input 0 | No write | No copy | None |
| Direct, wrong copy | 0110 | Any other four bits | 3,360 |
| Miss, wrong copy | 1010 | Any other four bits | None |

In each positive the generated marked one is at site 89 on tick 18.
Both first writes decode to the logical flag `0110`. The miss is a
disagreement in the literal data taps. For each of the fifteen wrong
copy tests the history through tick 5,773 is identical. The early
report survives, and the later report disappears.

The [replay](watch_head_canal_reprise.py) also tests all fifteen
alternative physical first writes in direct mode. Each removes both
reports. The same happens when lowering the generated mark or the
reread one. Forcing the mark high or forging the later literal flag
on a zero control never triggers the detector in the scan.

## Installation and evidence

At negative sites take the 137-cell Duet plate. Sites 0 through 41
contain `0xe0aa9c7f2a` low bit first. At 42 through 82 put the same
41-bit field as Encore. All higher sites are zero. The input is site
73. The four copy sites are 5,832, 5,831, 5,829 and 5,827.

```sh
make orbit_fast
python -m research watch_head_canal_reprise
python -m unittest discover -s tests -p test_watch_head_canal_reprise.py
```

This is a computational result. All 57 histories are checked through
tick 24,101, with a separate exclusion of the alarm word in all 137
plate phases. At that time the steering front has passed the detector.
For the underlying front invariant see
[Retry Anchor](../../../Rule30/CompassQueueFlareRetryAnchor.lean).
Encore's Lean oscillator proof concerns a different western field.
Reprise does not yet have its own Lean proof of the scan or of the
front after these edits. The receiver has a finite operating window,
so this does not establish reliable delivery from arbitrary late marks.
