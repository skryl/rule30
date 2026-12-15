# Two signed counters and a programmable clock

[Rule30/DoubleCounter.lean](Rule30/DoubleCounter.lean) gives a full-row return
and two exact detectors. The input is a 16-bit mask `m`, a phase `A` modulo
16 and two independently specified integers `B,C`. Every 64 ticks the
same encoding returns with the following simultaneous updates.

```
A' = (A - 1) mod 16
B' = B - [A != 0]
C' = C - ((B mod 2) XOR m[A])
```

Run `python double_counter.py 2 3 2 --mask 0x64e5 --rounds 8 --edit` from
the repository root. The script checks a full-row return and decodes the
input, then replays an uninterrupted orbit. The edits are separate runs.

* [DOUBLE_PORT.md](DOUBLE_PORT.md) describes the moving controller. Its
  28 cells evolve under Rule 30 and expose the parity bits. The table is
  also stored in the initial row.
* [DOUBLE_COMPARE.md](DOUBLE_COMPARE.md) describes the comparison programs,
  their exceptions and the limit of what can be read from the controller.
* At command dates a marker at sites 0 through 8 signals at least one
  zero. Sites 9 and 10 are active-low reports. Site 9 one tick later
  is low exactly for a joint zero **given the marker**. The temporal
  decoder uses a separate 64-tick warmup. At site 0, in chronological
  order, `010110001`, `001101001`, `011101001` report B, C, both.
  The joint case alone needs just `11?01?01` in the last eight samples.

The zero reports are compiled into a finite region using the exact
drift of the counters over 32 commands. They can drive physical gates,
but they do not choose the next counter instruction. The alarm is
decidable. A general zero-dependent loop remains open.
