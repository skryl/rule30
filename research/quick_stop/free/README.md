# The clock reads the evolving row

Watch **site 3 every tick** from tick zero. Before the break it repeats

```text
10101111100 10101111100 10101111100 ...
```

The first extra high completes **11101**. This five-sample word appears
exactly once on a positive run and never on a negative one. The same
tick displays **11011** at sites 0 through 4. Neither observation
requires knowing the trial number, cycle phase or input.

From that tick onward, **every window of 45 samples at site 3 contains
a disagreement eleven ticks apart**. A shifted version of the original
rhythm cannot resume. Any eventual positive period must be a multiple
of eleven and at least 22. Other long-term behavior remains possible.

The [Lean entry point](../../../Rule30/QuickStopFreeCode.lean) uses the namespace
`Rule30.Quick.Stop.Free`. The [replay](quick_stop_free.py) checks the
finite tables and reads the ordinary Rule 30 light cone.

## A late positive

Place `0x21a5a8e` at sites 1 through 26, bit zero at site 1. Use a
blank tail on the right and the same period-143 western installation
described below for every input. The first seven-cell trial reads 33.
The next ones read 49, 55, 2, 111, 79 and 74. These values come from
the evolving row. Across the first 123 unsuccessful trials, the replay
visits 17 distinct values. The next trial succeeds.

| Tick | Observation |
| ---: | --- |
| 1,353 | Trial 123 reads 125 at sites 21 through 27 |
| 1,375 | The five-cell test at sites 7 through 11 succeeds |
| 1,384 | Site 4 is high and sites 0 through 4 display 10001 |
| 1,385 | Site 3 completes 11101 and sites 0 through 4 display 11011 |
| 1,388 | Sites 0 through 4 display 00000 |

Each of these three spatial words occurs exactly once on the entire
trajectory. The table uses zero-based trial numbers and ordinary ticks.

On a separate copy, invert **site 22 at tick 1,353**. The seven-cell
operand changes from 125 to 127. Seven cycles later the edited row is
in a permanent neutral state. Site 3 follows the waiting rhythm
throughout its entire history, including those seven cycles.

## A permanent negative with a live input

Place `0x1aaa5a8e` at sites 1 through 35. All later sites can be
arbitrary. The seven-cell trial alternates 42 and 79 forever and the
clock keeps its rhythm.

Invert **site 22 at any trial boundary** on a separate copy. The first
break follows after 43 ticks on an even trial and 32 ticks on an odd
trial. This works for every natural trial index with the same
unmodified initial row.

| Ordinary operand | After the one-cell inversion | Break delay |
| ---: | ---: | ---: |
| 42 | 40 | 43 |
| 79 | 77 | 32 |

The two ordinary examples evolve from their initial rows with no
intervention. The single-cell changes test causal dependence.

## How the two detectors work together

Every trial starts with the same western field and the fixed word
`0xa5a8e` at sites 1 through 20. Pack the next seven cells, starting
at site 21, in increasing order of significance as u. Read bit u
of each of the following disjoint masks.

| Mask | Number of operands | Result |
| --- | ---: | --- |
| `0x282828a8282828a8282828a8282828a8` | 36 | Break after 32 ticks |
| `0x11001100110001001100110011000100` | 14 | Break after 43 ticks |
| Neither | 78 | Twenty-cell entrance restored after eleven ticks |

All cells east of site 27 are arbitrary. On a reset the next
operand comes from the new row. On a positive trial the decision is
final. It reaches a smaller five-cell test two or three cycles later.

That smaller test also works by itself with just `0xe` at sites 1
through 6 and all further sites free. At each eleven-tick boundary
pack sites 7 through 11. The triggering values are 0, 8, 14, 18, 22,
24 and 30. A miss restores the six-cell entrance. A hit raises site
4 nine ticks later and breaks site 3 one tick after that. The proof
checks entry into the [QuickStop](../overview/README.md) latched state by 33
ticks after the five-cell hit.

Both entrances use the same western half-line. Begin with the pair
of eleven-bit words `(a,b)=(0x7c3,0x38)` at site 0. Install the low
bit of a. For each site one step farther west, replace the pair by

```text
(rotate_right_11(a, 1) XOR (a OR b), a).
```

After five sites the remaining word repeats every 143 cells.
There is no input-dependent western program or pulse list. The
finite checks allow both possibilities for the first free cell at
every ordinary step, using the [receiver](../../../Rule30/QuickStopFreeTable.lean)
and [sender](../../../Rule30/QuickStopFreePortTable.lean) tables.

## A finite input format

The optional `Port.code` encoding begins with the permanent negative.
For every input bit j that is high, invert the initial cell at site
21+j. These are changes at initialization only. The empty input and
any all-zero input preserve the infinite negative. The encoding covers
every primed row that eventually agrees with the blank right tail.
Python `encode(bits)` uses the same low-site-first convention.

## Scope and proof guide

The tests can continue indefinitely. There is no assumed upper
bound on the first successful trial. The explicit late example
proves one finite latency. The neutral example proves indefinite
sensitivity to an intervention. These facts alone do not establish
arbitrarily late *unmodified* first hits or a reduction from
unrestricted cyclic-tag halting.

| Theorem in `Rule30.Quick.Stop.Free` | Guarantee |
| --- | --- |
| `Armed.reset`, `Armed.candidate`, `Armed.latch` | Six-cell reset, phase-9 input, phase-10 response and permanent transition |
| `Armed.exact_word`, `Armed.spot`, `Armed.exact_stop` | Temporal and spatial observations equivalent to the first hit |
| `Armed.irreversible`, `Armed.lower` | 45-sample bound and restriction on all eventual periods |
| `Port.Primed.reset`, `Port.Primed.flight`, `Port.Primed.exact` | Every seven-bit trial and its exact delay |
| `Port.late_first`, `Port.late_break`, `Port.veto` | Trial 123, break at 1,385 and the all-time veto |
| `Port.encoded`, `Port.literal`, `Port.finite`, `Port.capture` | Fixed exteriors, one-cell input bits, finite coverage and empty-input silence |
| `Port.alternating`, `Port.Neutral.history`, `Port.neutral_lag` | Infinite negative orbit and causal inversion at every trial |

```sh
make orbit_fast
python3 -m research quick_stop_free --show-inputs
python3 -m research quick_stop_free --edit 123
python3 -m research quick_stop_free --neutral
python3 -m research quick_stop_free --neutral --edit 122
python3 -m unittest discover -s tests -p test_quick_stop_free.py
lake build Rule30.QuickStopFreeCode
```
