# Every shorter wait is possible

[Try all 1,007 delays](https://rule30.computer/#circuits?demo=growth&mode=qchord&word=500&t=5505).
Slide to a number of misses, then jump between the warning at
site 20 and the break at site 3. See the
[criterion for arbitrary delays](../free_boundary/README.md).

The first report times for the [autonomous site-3 clock](../free/README.md)
form an initial segment of this progression, possibly the whole thing.

    32, 43, 54, 65, …, 32 + 11j, …

We prove **every one of the first 1,007 dates**, through tick 11,098.
No gaps are possible even beyond that. It remains open whether the
segment is infinite. The first report here is the unique temporal
word `11101` at site 3. Every subsequent 45 samples include a
disagreement eleven ticks apart.

## Constructing the input

Choose any j from 0 through 1,006. All examples share the same
western half-line, the same twenty-cell entrance to its east and
the same blank eastern background. There are no edits at runtime.

* Start with [Chord](../chord/README.md) board 67, choice 66.
  Its first successful trial follows 1,006 misses.
* During preparation, evolve this reference for 11(1006−j) ticks.
  Take the next 11j+5 cells starting at absolute site 21. Each bit
  of the input toggles one cell of the standard neutral seed to
  the copied value. Sites beyond this interval can be arbitrary.
* Start the new row at tick zero. The first [site-20 warning](../free_lead/README.md)
  is at 11j+5, and the site-3 break at 11j+32. Alternatively
  copy a uniform 11,071 cells at every choice. The resulting
  1,007 words are pairwise distinct.

For j = 500 the reference is sampled at tick 5,566. The new row
has a first warning at tick 5,505 and a first report at 5,532.
This is a choice of **delay at initialization**. Different delays
may change many input bits. Chord separately obtains 67 choices
by changing just one initial bit.

## Why this works for arbitrary later witnesses

Each failed trial restores the entrance after eleven ticks on
the same orbit. A first success after any positive number of
misses always has delay 32. The exceptional initial response of
43 ticks is already realized by a fast response after one miss.

Take any successful row with k misses. If k ≥ j and the trial is
fast, begin instead 11(k−j) ticks along that orbit. [Fast.advance](../../../Rule30/QuickStopFreeSpan.lean)
keeps the first success and removes the preceding unwanted misses.
The first warning is precisely 27 ticks before the report. The
past cone of that entire warning history ends at site 20+11j+5.
Agreement through there suffices on the right. The western input
is the prescribed entrance on every restart.

[Fast.compile and finiteTest](../../../Rule30/QuickStopFreeSpanCut.lean)
therefore reduce any particular proposed number j of misses with
a fast response to a finite search on 11j+5 bits, even when the
original candidate has an infinite eastern continuation.
[Span.exact and noMissingDates](../../../Rule30/QuickStopFreeSpanBoard.lean)
classify all possible report times in terms of these finite tests.

A single impossible index would establish a uniform upper bound.
The largest successful example so far only supplies a lower bound.
The extraction does not decide when an unknown program halts.

```sh
make orbit_fast
python3 -m research quick_stop_free_span 0 1 500 1006
python3 -m research quick_stop_free_span --all
python3 -m research quick_stop_free_span --uniform 500
python3 -m unittest discover -s tests -p test_quick_stop_free_span.py
lake build Rule30.QuickStopFreeSpanBoard
```
