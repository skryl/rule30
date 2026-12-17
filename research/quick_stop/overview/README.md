# A local oscillator that cannot recover after a mark

Watch **site 5** every tick, beginning at tick zero. Its waiting
word is

```text
01100100111 01100100111 01100100111 ...
```

The first missing high completes **000**. Remembering the two
preceding samples of this one cell suffices to detect the break.
Alternatively, compare each sample with the one eleven ticks earlier.
Both tests identify the same first break. Neither consults the input
length, clock phase or command history.

The stronger property concerns what happens next. **Every window of
32 samples starting at or after the break contains a disagreement
eleven ticks apart.** Even a shifted version of the old oscillation
cannot resume. If the site ever settles to any positive period, it
must be a multiple of eleven and at least 22. This leaves open other
long-term behavior.

The [proof entry point](../../../Rule30/QuickStopFlagsEdit.lean) imports the
results in `Rule30.Quick.Stop`. The construction also supplies a
four-site detector for every individual positive trial, a second
oscillator at site 3, and a single-cell intervention **before**
the first break of site 5.

## Example with two generated marks

Apply the six-instruction [Grove program](../../compass_queue/flare_grove/README.md)
to flags `0011`. Three full copying generations precede the test
pass. The first two flags fail and the last two succeed. Commands
and ordinary ticks both count from zero.

| Flag | Command | Site 0 reads the generated bit | 0001 at sites 0–3 | Site 5 |
| --- | ---: | ---: | ---: | --- |
| 0 | 269 | 982 | Absent | Repeating |
| 0 | 275 | 1,004 | Absent | Repeating |
| 1 | 281 | 1,026 | 1,027 | First missing high at 1,031 |
| 1 | 287 | 1,048 | 1,050 | Already broken |

On a separate copy invert **site 4 at tick 1,030**. The entire row
then equals the ordinary `0001` row at the same time. Site 5 agrees
with that companion through the complete history, including the
earlier ticks. Its first missed high moves to 1,053. On `0010`,
the same edit exchanges the future with `0000` and the oscillator
keeps its original rhythm forever. The earlier four-site report
already happened in both edited examples. The ordinary computations
have no edits.

The exchange applies to **any one flag**, even with earlier positives
or later positives. At the exchange tick exactly one physical site
differs between the two complete rows. The initial rows can differ
at many sites.

## What runs in the tag system

For a list of m = 2^d flags, place `100100` m times followed by
one six-bit block per flag. The blocks for zero and one are
`010000` and `001000`. Start at phase zero. Every command removes
the head and advances one phase. A zero appends nothing. A one uses
the following table.

| Phase | Appendant |
| ---: | --- |
| 0 | `100100100` |
| 1 | `010000` |
| 2 | `001000` |
| 3, 4, 5 | Empty |

Mark a one at phase five. The growing prefix shifts the flags into
test position after d+1 complete copying generations. The number
of six-command groups before the first test is

```text
N = sum over j = 0..d of (2^(d−j) · 3^j + m) + (3^(d+1)−1)/2.
```

The mark at command `6k+5` occurs exactly when k = N+i and flag i
is one. At every such phase, site 0 at tick `22k+14` equals the
source head. For every k ≥ N the proof identifies that head in
the actual appendants written so far. It covers zero flags, later
marks and subsequent visits. After the flags have gone the queue
continues to grow forever. In particular the all-zero flag list
leaves a running computation and a permanently intact oscillator.

A fixed comparison clock places source command j at tick
`22·floor(j/6)+3·(j mod 6)`. The state label can use the entire
physical row. There is one 0001 in the half-open interval of
each marked command and none elsewhere. The first report is at
`22k+15` and each later report at `22k+16` for its own k.
If the first mark is at `6k+5`, the first 000 at site 5 ends at
`22k+19`, one tick after the exchange point.

## The physical latch

The general circuit admits any stream of pulses with at least one
quiet cycle between pulses. A cycle lasts eleven ticks. The memory
starts clear. With pulse bit b in the current cycle and memory m
at entry, these values are on the ordinary orbit.

| Tick within the cycle | Site | Value |
| ---: | ---: | --- |
| 3 | 0 | b |
| 6 | 3 | Equality of m and b |
| 8 | 1 | Complement of m |

The next memory is m OR b. At site 3 the waiting word
`10101111100` first loses a high at tick 6 of the first pulse
cycle, completing 0110. Site 5 is two ticks later. **Two consecutive
aligned eleven-tick blocks at site 5 differ exactly when there has
been a pulse by the end of the newer block.** The latch persists
through all further trials.

The stored states protect 35 cells before a pulse and seven cells
afterward. Every cell beyond the initial 35 can be arbitrary.
The [transition certificates](../../../Rule30/QuickStopTable.lean) admit
both choices of the next free cell at every ordinary step. To
exclude equal post-pulse blocks at site 5, a second
[finite check](../../../Rule30/QuickStopFifthTable.lean) compares the seven
phases 0, 1, 5, 6, 7, 8 and 10 in two successive cycles. It tracks
all 128 possibilities on nine-bit spatial words. None survives
through both blocks for any permitted adjacent input pair.
The [period bound](../../../Rule30/QuickStopFifthPeriods.lean) uses incompatible
three-sample constraints at phases 4, 5 and 6.

## Encoding and scope

For the flag application, prepend N zero operands to the original
flags, then use zeros forever. Each operand gets a quiet cycle and
a trial cycle. For the input half-line, a neutral cycle specifies
the temporal pair `(0x7c3, 0x38)` at the western boundary, lowest
bit first. A pulse specifies `(0x7cb, 0)`. Only when the first
component is zero does the second constrain its neighbor. The
paired inverse rule installs the complete drive in the initial
row. At sites 1 through 35 place `0x1aaa5a8e`, lowest site first.
An isolated one at site `35+3m` distinguishes sizes in the full-row
proof. The left exterior has period 143, the right exterior is
blank, and the patch starts at `1−(5+286·(N+m))`.

The general receiver proof allows infinitely many pulses. The
finite tag installation has m independently chosen flags and keeps
running with neutral input after those tests. The number of
generated tests and the number of copying generations are unbounded
across inputs. The installer copies each flag to its own temporal
slot using only the length to determine the delay. It does not
select a first positive or compute a halt date. The copying
generations are accounted for by a delay. No physical copy of the
entire queue during that delay is claimed. An autonomous connection
to unknown future marks of an unrestricted tag system remains open.

## Replay and proof guide

```sh
make orbit_fast
python3 -m research quick_stop 0011 --edits
python3 -m research quick_stop 0000
python3 -m research quick_stop --all 8 --edits
python3 -m unittest discover -s tests -p test_quick_stop.py
lake build Rule30.QuickStopFlagsEdit
```

The [replay](quick_stop.py) rebuilds the three certificate families,
installs the full patch and compares actual Rule 30 samples with
a literal FIFO. The finite checks supplement the all-time Lean proofs.

| Lean result | Coverage |
| --- | --- |
| `Installed.decision`, `Installed.exact`, `Installed.exact_stop` | Site 3 computation, all four-site reports and the earlier oscillator |
| `Fifth.word`, `Fifth.detect`, `Fifth.latch`, `Fifth.irreversible`, `Fifth.lower` | First 000, first missed beat, block comparisons and possible periods |
| `Twin.exchange`, `Flags.Switch.history`, `Flags.Switch.veto`, `Flags.Switch.later` | Full-row one-cell exchange and complete edited site-5 histories |
| `Flags.grows`, `Flags.generated`, `Flags.record` | Continuing source growth, actual appendant addresses and stored verdict |
| `Flags.sim`, `Flags.functional`, `Flags.between`, `Flags.exact`, `Flags.signal` | Full-row correspondence, every source mark and the site-5 stopping criterion |
