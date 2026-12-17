# Two possible first issues after three misses

Start the [site 3 clock](../free/README.md) with the fixed
western field, sites 1 through 20 packed as `0xa5a8e`, and
arbitrary cells east of 20. Each trial reads sites 21 through 27,
low site first, directly from the evolving row.

After **three or more misses**, the first issue can have only
**two** operands. Site 20 distinguishes them four ticks after
its first [early warning](../free_lead/README.md).

| Operand | Site 20 at warning + 4 | Ordinary break | Break with the site 10 edit |
| ---: | ---: | ---: | ---: |
| 39 | 0 | 32 | 76 |
| 125 | 1 | 32 | 54 |

Break dates in the table are relative to the successful trial.
The edit is the [single inversion](../free_ten/README.md) at
site 10 on that trial, on a separate copy of the orbit. The
ordinary orbit and both ordinary oscillator readings are
autonomous. The prediction uses the ordinary trace. The edit,
when tested, precedes the warning by five ticks.

Even after just two misses, the edited break is either 54 or
76 ticks from the successful trial. The longer 98-tick alternative
requires at most one prior miss.

## One changed cell

Leave the eastern tail zero after site 30. The following two
initial rows differ at site **28** only. Their first four trials
miss, their first issues are both at tick 44, their site 20
warnings both finish at 49, and their site 3 clocks both
break at 76.

| Sites 1 through 30 | Five operands | Site 20 at 53 | Break if site 10 is inverted at 44 |
| --- | --- | ---: | ---: |
| `0x37fa5a8e` | 127, 23, 74, 15, 39 | 0 | 120 |
| `0x3ffa5a8e` | 127, 55, 119, 63, 125 | 1 | 98 |

The same test on `0x21a5a8e` has 123 initial misses. Its
warning finishes at 1358, followed by a high at 1362. The
ordinary site 3 break is at 1385. With the separate edit at
1353 the break comes at 1407.

## Exact sets

Immediately after two misses, the possible first issues are
7, 29, 39, 45, 93 and 125. After three, the only possible
issues are 39 and 125. At that point the only possible
misses are

```
2  10  15  23  34  42  49  55  63  74
79  87  97  98  106  111  113  119  127
```

Each of the six first issues occurs on trial 2 and each of
the twenty-one operands occurs on trial 3, counting from zero.
The upper bounds apply at all later eligible trials because
the receiver can be restarted at any earlier miss. This
constrains which operands can arrive. It imposes no upper
bound on how many misses can precede them.

## Checks

The Lean entry point is
[QuickStopFreeWavePair.lean](../../../Rule30/QuickStopFreeWavePair.lean).
In `Rule30.Quick.Stop.Free.Port.Map.Wave`, `second` and
`classify` restrict the actual input cells after two or three
misses. Theorems `exactTwo` and `exact` give the converses at
those two returns. Theorem `report` combines both clocks, the
extra sample at site 20 and the effect of the edit. Theorems
`one` and `pair` check the example differing only at site 28.

The proof covers 33 ticks of ordinary evolution, carrying between
27 and 33 eastern cells. It then uses separate covers for the
unmodified site 20 bit and the edited response. Every transition
allows either value of the first unknown eastern bit.

```sh
python -m research quick_stop_free_wave --validate --pair
python -m research quick_stop_free_wave
python -m research quick_stop_free_wave --neutral
python -m unittest discover -s tests -p 'test_quick_stop_free_wave.py'
```
