# The second through fourth dependent sweeps

The first [depth experiment](depth.md) stops at a genuine coupling.
Once one block contains a single zero, that zero changes which
positions of every later block the next substitution selects. The
plain board carries **five** states through an arbitrarily long
sequence of these choices.

Take any nonempty useful input with up to four zeros. Each useful
bit b starts as 2^d copies of `0b` in the eight-rule source. Put
one physical copy of b at each lane center minus two, on the
unchanged period-five carrier. Every other site is independent of
the data. A zero is called cold and a one is called live.

* For every d the scheduled observations match the complete tape
  and cursor at every pass through **2d + 7**.
* For d ≥ 1 they continue through **2d + 11**. At the third dependent
  X pass the cursor is high exactly on all-live input. In this
  language that is equivalent to running forever.
* A five-state panel exists even with more zeros. Its meaning as a
  cursor and halt classifier has narrower hypotheses.

These results use one ordinary Rule 30 trajectory. The tape observer
has fixed date and coordinate formulas, vacant-slot removal, and
physical selector bits. It is an external reader. A stationary
alarm requires an independent proof on all ticks.

## The physical table

Use r at least the [depth separation radius](../../../Rule30/TrackSpoolBundle.lean).
Write `S = 11100111001110011100` and read east to west. Each
lane has exactly `20 (2r + 5)` sites.

```text
S^r     11b00 (11100)^19     S^r
incoming  100 sites          outgoing
```

A prefix returns on its right-moving rays after 30·2^e ticks if e
is at least its width. On the row **24 ticks earlier**, every
incoming and outgoing panel repeats r times. A live b preserves
the state. A cold b advances A → B → C → D → E → D → E and so on.

| Earlier cold count | State | Panel in ray order | Offset 7 | Offset 8 | Offset 14 |
| --- | --- | --- | --- | --- | --- |
| 0 | A | `10011100111001110011` | 0 | 1 | 1 |
| 1 | B | `10111011000111000100` | 1 | 0 | 0 |
| 2 | C | `00010100001010001011` | 0 | 0 | 0 |
| Odd ≥ 3 | D | `00100101110110001110` | 1 | 1 | 0 |
| Even ≥ 4 | E | `10100010110001010000` | 0 | 1 | 0 |

On the last lane use the outgoing panel. Offset 7 low means phase
4 for the first dependent X. Offset 8 high means phase 4 for the
second. Offset 14 high means phase 4 for the third. Offsets start
at zero. Adjacent X and Y reads on the physical board use increasing
return exponents e, e+1, e+2 and so on. The times are immense even
for tiny words. The inverse scan is a mathematical way to certify
what ordinary Rule 30 produces at those times.

[Table](../../../Rule30/TrackSpoolFiveTable.lean) ·
[Orbit](../../../Rule30/TrackSpoolFiveOrbit.lean) ·
[Board](../../../Rule30/TrackSpoolSecondBoard.lean)

## How the two carries differ

Write N = 2^(2d+1). At the boundary after 2d+3 passes every live
lane carries the Y script of N pairs. Every cold lane carries the
script of one zero. The next X is X1 below. The terminal phase
of X1 chooses the two alternatives for X2.

| Incoming state and b | X1 contribution | X2 at X1 phase 4 | X2 at X1 phase 0 |
| --- | --- | --- | --- |
| A or E, live | 2N pairs | 4N pairs | 2N zeros |
| B or D, live | N zeros | N/2 zeros | N/2 zeros |
| C, live | 2N pairs | 2N zeros | 2N ones |
| B, cold | One zero | Empty | One zero |
| D, cold | One zero | One zero | Empty |
| A or C, cold | Empty | Empty | Empty |

Here a pair is `01`. Before the first cold and after the second
cold the first parity agrees. The second parity differs. For
example, on an input with two cold positions the live groups before
the first grow to 4N pairs while those after the second become 2N
zeros. Independent one-bit lane outputs cannot supply that choice.

The physical observer takes three local selections per lane. For
the outer live group, incoming offset 14 selects outgoing offset
14 or incoming 15. For the odd group incoming 7 selects outgoing
7 or incoming 7. For the inner group incoming 16 selects outgoing
10 or incoming 16. The 100-site region supplies the second and
fourth cold pulses at offsets 21 and 41. The phase bits select
the lengths of the probed banks and the Y scripts. The script
templates specify which positions sample a conditional mark and
which sample a dedicated padding zero. Only completely vacant
slots are removed. No observer step computes the running parity
or looks up the original bits.

[Source](../../../Rule30/TrackSpoolFiveSource.lean) ·
[Physical rails](../../../Rule30/TrackSpoolFiveRails.lean) ·
[Slots](../../../Rule30/TrackSpoolFiveSlots.lean) ·
[All passes through X2 and Y2](../../../Rule30/TrackSpoolFiveRead.lean)

### Fewer selections on the two-cold subfamily

For at most two cold positions the 100-site transient gives eight
different middle marks. At d = 0 or 1 these suffice for all middle
letters, with no extra local selection. At larger d the same
simplification works with a supplied cut separating the first
and second possible cold bits. Read the incoming middle panel
before the cut, the outgoing one afterward. Alternatively one
physical bit per lane selects the side, for any d with no cut.

[Transient](../../../Rule30/TrackSpoolSecondRun.lean) ·
[Fixed cut](../../../Rule30/TrackSpoolSecondWindow.lean) ·
[Single selector](../../../Rule30/TrackSpoolSecondSelect.lean)

## Eventual exhaustion and the third cursor

With one or two cold bits, X2 enters phase zero. The next sweep
contains only zeros. With three or four cold bits X2 is at phase
4. Exactly one odd write remains. At d ≥ 1, X3 is at phase zero
with all contributions either aligned pairs or even runs of zeros.
The next thinning erases every one. All-live input continues to
double. The separate proof of eventual exhaustion is what gives
the third cursor at offset 14 its significance.

The width hypothesis is real. At d = 0 input `010101111111`
returns to the isolated pair `01` at phase 4 on turn seven and
grows forever. Every d ≥ 1 on the same useful input halts. The
physical panel by itself cannot tell the two cases apart.

[Halting classification](../../../Rule30/TrackSpoolFiveHalt.lean) ·
[Counterexample](../../../Rule30/TrackSpoolFiveBoundary.lean) ·
[Third source turn](../../../Rule30/TrackSpoolFiveThird.lean) ·
[Third physical turn](../../../Rule30/TrackSpoolFiveThirdRead.lean)

### The fourth sweep and the zero queue

For one through four cold symbols, X4 has phase 0 and only zeros.
Divide the live sites into groups A, B, C, D and E by the number
of earlier cold symbols. In the table each letter means the size
of that group. The zero count is 2^(2d−2) times the indicated sum.

| Cold count | Sum |
| --- | --- |
| 1 | 4A + B |
| 2 | 16A + B + 4C |
| 3 | 4A + B + 16C + D |
| 4 | 64A + B + 4C + D + 16E |

The physical observer reads raw slot banks for X4 and Y4. The
following formula describes the later **source** states. Pack
a length L and phase bit p into J = 2L − p. Each subsequent
turn shifts J right one bit. The current length is ⌈J/2⌉ and
the phase bit J mod 2. After k turns the queue is empty exactly
when 2^k exceeds the initial J. All-live input doubles instead.

[Fourth physical turn](../../../Rule30/TrackSpoolFiveFourthRead.lean) ·
[Sum and exhaustion](../../../Rule30/TrackSpoolFiveScore.lean) ·
[Packed transition](../../../Rule30/TrackSpoolShift.lean) ·
[Sharp boundary and compiler](edge.md)

## Replay

```sh
lake build Rule30.TrackSpoolSecondSelect Rule30.TrackSpoolFiveFourthRead Rule30.TrackSpoolFiveScore
python3 -m research.track.spool.second 10101010 1
python3 -m research.track.spool.second 10101010 0 --literal
python3 -m unittest discover -s tests/python/track -p 'test_track_spool*.py'
```

The [replay](second.py) compares independently reconstructed
physical panels with direct cyclic-tag commands. Its compact
mode checks the state before and after a twenty-site block before
using repetition. Literal mode scans every cell of the finite
late ribbon with enough room for all late slots. Neither mode
runs the tower-sized early schedule tick by tick. The
[tests](../../../tests/python/track/test_track_spool_second.py)
exercise all words up to six useful positions in the stated domain.

The board size and read dates are chosen from the input dimensions.
Five distinct physical states and an arbitrary separation between
four cold sites do not constitute an unbounded queue controller.
Universality remains open.
