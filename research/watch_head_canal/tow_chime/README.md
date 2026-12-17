# Tow Chime — the first clock break in one column

Watch site **0** on the same ordinary [Tow](../tow/README.md)
boards. Take a report whenever that site has three highs at ticks
`s`, `s+1`, `s+11`. Try every s starting at zero. A twelve-bit
shift register suffices. The test has no input, clock phase or deadline.

For every distance index n and every X/Y word with one terminator,
the 137-tick oscillator runs exactly from initialization. If the
first command empties the tape, the first deviation at site 0 is
a high replacing a low at tick **121082 + 8905n**. It completes the
first three-high report on that very tick, 26 ticks before the
54-cell horizontal detector. Every other input keeps the exact
oscillator forever. In a replay at n = 0, the ending twelve bits are
`110000111101` for the terminator and `110000111100` on both controls.

The verdict survives every replacement of the two contacts in the
following precise sense. For every selected port time and distance,
every suffix producing the required port, and all four possible pairs
placed there, the clock first breaks on schedule iff both actual bits
are low. If either bit is high the entire trace equals the untouched
plate. These causal tests are separate from the ordinary runs.

## Why three highs work

On an intact plate, eleven ticks move the pattern by one site.
Two successive highs force the left neighbor to have been low by
Rule 30, so the eleven-tick sample must be low. The returning marker
changes it to a high on its last approach from x19. The proof checks
every intervening tick with an arbitrary right continuation.

All three-sample patterns at distinct offsets spanning at most ten ticks
occur on the intact plate. All four pairs occur at every lag from 1 to
136. Eleven is therefore the minimum span for a forbidden triple **on
this plate**. Comparing two samples 137 ticks apart could also detect a
clock break.

The sender still has a prescribed appointment at tick 768. The
receiver's permanent silence for later X0 exhaustion illustrates
the remaining gap to an arbitrary-time halt signal.

Import `Rule30.WatchHeadCanalTowChimeSpan`. The results are
`test`, `first`, `live`, `physical`, `short` and `pair` under
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow.Chime`.

```sh
make orbit_fast
python -m research watch_head_canal_tow_chime --diagnostic
python -m unittest discover -s tests -p test_watch_head_canal_tow_chime.py
```
