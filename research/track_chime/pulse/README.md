# Pulse — vertical clock breaks from live commands

On the [Octet board](../octet/README.md) a programmer can now get
every command bit by comparing two ordinary Rule 30 cells **in the
same column** exactly 73,400,320 ticks apart. The tested column
moves east between commands. An external observer still chooses where
and when to listen. No run length or halt time is supplied in advance.

The test at time `t` and site `x` is

```
broken(t, x) = cell(t, x) XOR cell(t - 73400320, x)
```

A high is the first break after a certified interval of repetition at
that column. A low keeps the repetition through that checkpoint.
Nothing is claimed about breaks outside those windows or whether the
repeating trace has a shorter period. The same raw test works at every
checkpoint, without looking up the initial polarity of the tap.

## How the bits get there

1. The live Octet receiver has a common western control. It repeats
   every 70 slots of 1,048,576 ticks, whatever the actual receiver data.
   A radius-one light cone proves that at every column at or west of
   −1,048,576 the entire vertical trace repeats with period
   `R = 73,400,320`.
2. Let `i` be the zero-based command number. The online observer uses
   the elapsed-time counter from [Track Uniform](../../track/uniform/README.md).
   It takes that command's sampling time minus one tick and multiplies
   by `2^(12m)`, calling the result `T`. This shifts the moving clock's
   tap to `j = tap(3i + 1 + 12m)`. The factor is 1 modulo 35, so the
   change preserves the phase used to recognize the halt triple.
3. At time `T`, every site strictly east of `T + j` is an exact copy of
   the initial row translated by `T`. The site `T + j` agrees with that
   copy for a low and is inverted for a high. This is proved from the
   clock's dyadic period and the actual tag tape.
4. Rule 30 depends permutatively on its left neighbor. Thus the leading
   difference travels one cell east per tick. For a selected distance
   `u = 2R + k`, the column `x = T + j + u` is an undisturbed copy of the
   oscillator's column `j + u` until time `T + u`. At that instant the
   bit at `x` differs from the earlier period exactly for a high. For
   every `R ≤ s < u`, `broken(T + s, x)` is false.
5. The unchanged finite input works with the fixed choice
   `m = 12,500,000`. The bound `j ≤ 38 − (3i + 1 + 12m)` guarantees at
   least the offsets `0 ≤ k ≤ 2,000,000 + 3i`. All these copies occupy
   adjacent columns, one tick apart. The full strips for successive
   commands are disjoint and occur in order. The large time multiplier
   is a proof bound, far beyond a practical simulation.

## Missed observations

Pick any available offset divisible by 35 on each command, independently.
For example, the observer can ignore the first 56,000 phase-preserving
copies and read offset 1,960,000 on every command. It can use that late
copy to update its own schedule. The observer sees the same data and
the same phases as with the first copies. Its three consecutive high
phases 26, 23, 26 occur exactly when the encoded two-counter computation
halts. This tolerates omitted observations. The copies share one
causal front, so a physical corruption of that front is a different
problem.

## What remains

The observer still calculates moving taps and dates, selects the
crossings, and recognizes the three-high pattern. Octet's stationary
gate is on the same orbit, but its contacts have not been shown to
receive those bits. There is no proof that a fixed local alarm on
this row signals halting.

## Lean

* [Clock](../../../Rule30/TrackChimePulseClock.lean) proves the translated row
  and the polarity of the leading difference.
* [Wing](../../../Rule30/TrackChimePulseWing.lean) proves the vertical period,
  undisturbed prefix and crossing.
* [Read](../../../Rule30/TrackChimePulseRead.lean) proves the online observer,
  the silent intervals and the whole train of copies.
* [Route](../../../Rule30/TrackChimePulseRoute.lean) proves phase, timing grid
  and separation in both space and time.
* [Detect](../../../Rule30/TrackChimePulseDetect.lean) proves recovery after
  missed observations and the script theorem for the fixed interpreter.
