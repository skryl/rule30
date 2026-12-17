# A stationary receiver can distinguish two incoming symbols

The [steering background](../steer/README.md) supports a second
westbound symbol. At the first clock break, a receiver at fixed
sites reads **fast or slow** without knowing the launch time,
distance or phase. A third register moves east and leaves the
receiver quiet forever.

| Symbol | Low bits as an integer | Width | Repeats every | Displacement | Minimum starting site |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fast | 8 | 4 | 65 ticks | −19 | 5 |
| Slow | 0x306 | 11 | 38 ticks | −9 | 1 |
| Escape | 0xaa9c7f2a | 32 | 11 ticks | +1 | 11 |

Start the register at site J with its least significant bit first.
Every site higher than the register is free. For i below J use bit
(i − J) mod 137 of `0x616731d99ced277392fc8e7f03e9c0c217`.
[Motion](../../../Rule30/QuickLibrarySteerDuetMotion.lean) proves that the
slow packet repeats indefinitely and restores the entire periodic
half-line in its shifted coordinates.

## Read once at first contact

Compare the raw bits at −137 and 0 on every tick. While equal,
stay silent. On the first difference read sites −1 through 6 in
increasing order, with site −1 the low bit of the resulting byte.
Report slow precisely for the following byte values, fast otherwise.

```
45 69 96 97 226 109 14 36 253
```

The [first-contact theorem](../../../Rule30/QuickLibrarySteerDuetResult.lean)
covers every distance in the table and every eastern continuation.
It checks [all intervening ticks](../../../Rule30/QuickLibrarySteerDuetFront.lean)
and [all crossing cases](../../../Rule30/QuickLibrarySteerDuetRead.lean).
The receiver can stop immediately. This is a single transmission,
with no guarantee on the output after first contact. A general
cyclic tag halt still needs a physical sender and a clear path.

## The arrival time can be exactly the same

For every n ≥ 0 compare a fast launch at 680 + 722n with a slow
launch at 543 + 585n. The two starting sites differ by a multiple of
137, so the backgrounds have the same phase. Both symbols reach the
receiver on tick **2303 + 2470n**. On both runs the entire line from
site zero westward is identical through that tick, inclusive.
Yet site **1** then reads one for fast and zero for slow.
[Tie](../../../Rule30/QuickLibrarySteerDuetTie.lean) proves all four facts.
Thus even a receiver supplied with the exact arrival time and every
earlier western cell needs the approaching data to determine the bit.

## Check the result

```sh
lake build Rule30.QuickLibrarySteerDuetTie
make orbit_fast
python -m research quick_library_steer_duet --distance 137
python -m unittest discover -s tests -p test_quick_library_steer_duet.py
```

The three runs at distance 137 return fast at tick 439, slow at tick
576 and no report within the escape replay. The tests cover 137
successive distances for each incoming symbol, three equal-time
pairs and two escapes. Lean proves permanent silence for escape.
The [branch certificate](../../../Rule30/QuickLibrarySteerDuetTable.lean)
and [trace](../../../Rule30/QuickLibrarySteerDuetTrace.lean) allow distinct
prefixes at intermediate ticks, proving the result independently
of every unknown bit on the eastern side.
