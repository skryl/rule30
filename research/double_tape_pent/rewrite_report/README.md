# Terminal alarm for remote rewrites

A finite [rewrite program](../rewrite/README.md) has a
stationary, all-time output when each distance k is at least 142 and
each pass takes at most 9292 ticks. A pass with D commands takes
3209 + 11k + 73D ticks. For D = 10 this permits all k from 142
through 486. The tape contains no reporting cards between passes.

The detector checks one fixed word on sites −9698 through −1. Its
only possible firing time is 6566 ticks after the last return, and
it fires then exactly when the final phase is 0. The same detector
works for all programs, lengths, starting phases and payloads meeting
the bounds. The compiler adds a five-state projection and a fixed
trit delimiter. All initial rows have the same period-101 western
exterior and a blank eastern exterior.

Import `Rule30.DoubleTapePentRewriteReportCode`. Names below are
relative to `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Report`.

* `start`, `Ready.advance` and `trace` give the phase and lower tape
  at every pass, including each rewritten command.
* `gap_word` finds 285 consecutive low sites in the empty interval
  between the two moving inputs. `away` uses that word or the final
  projection command to exclude any alarm up to 9292 ticks earlier.
* `pulse` gives the all-time equivalence. `terminal`, `physical` and
  `output` give the fixed-exterior encoding. Its length is bounded by
  `Pent.Report.linear` at the erasure time, 9696 ticks after the
  possible report.
* `edited` gives the complete future alarm set after flipping just
  the freshly written command bit. `hit` applies to any replacement
  certified by `Pass.accept`, even if the whole eastern suffix beyond
  the guard is discarded.

The raw replay below flips site −145 at tick 143. The first low
control has just combined with a high preloaded digit. Replacing
that one written bit switches the downstream packet, the next
control, the second write and the terminal alarm.

```python
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass
from research.double_tape_pent.rewrite_report.double_tape_pent_rewrite_report import patch

program = Pass(142, 1), Pass(486, 0, (140453,)*10)
report = patch(program, 0)
assert report.hits() == []
assert report.hits(flip=(143, -145)) == [report.date]
```

This is an exact finite readout. The program and the data digits
of later commands are loaded in advance. The evolving control enters
each write physically.

```sh
lake build Rule30.DoubleTapePentRewriteReportCode
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_pent_rewrite_report.py -v
```
