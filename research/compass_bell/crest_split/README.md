# A late generated comparison from two independent inputs

[Split.installed](../../../Rule30/CompassBellCrestSplitEncoding.lean)
gives a single-valued simulation of a fixed 36-phase binary
cyclic tag table on a restricted family of literal tapes. The
answer is the first occurrence of **01 at sites 0 and 1**,
watched on every ordinary Rule 30 tick. No occurrence is
possible at any time on a negative input. The answer language
is nonregular even on the specified tapes.

One tick before each live visit to phase 15, the literal source
head appears at site −1, and it persists for the detector tick.
On every true comparison and every tie it controls the next
detector value. In a separate diagnostic run, setting that
single site high or low gives the corresponding next result.

## The source computation

One token of length L with high offset k is a single one among
L−1 zeros. All offsets are zero based.

| Token | L | k |
| --- | --- | --- |
| C | 12 | 0 |
| G | 24 | 1 |
| U | 18 | 2 |
| D | 18 | 3 |
| P | 36 | 4 |
| Q | 36 | 5 |

The binary [table](../../../Rule30/CompassBellCrestSplitBase.lean)
has mark 15. For a high at phase 6j+r the output depends on r.

* At 0 write C for j = 4.
* At 1 write G for j = 0.
* At 2 write U for odd j.
* At 3 write D for even j.
* At 4 write PQ and at 5 write QP.

All unspecified outputs are empty. Take any h ≥ 0,
0 ≤ m < 2^h and 0 ≤ n ≤ 2^h. The literal source tape is

    C^(3^h) U^m D^n U^n D^m G^(3^h) P.

For h positive, every third initial clock token survives.
The first half U^m D^n retains D at even positions and U at
odd positions. Its new counts are

    m' = floor(m/2)
    n' = floor((n+1−(m mod 2))/2).

[Split.smaller](../../../Rule30/CompassBellCrestSplitCompare.lean)
proves m' < n' exactly when m < n. The complemented mirror
of this half restores the phase. Every third G survives.
The final payload follows the Thue–Morse substitution.

The first h passes are unmarked. At the next pass, one C
advances the phase to 12. The surviving first half is exactly
one D if m < n, and empty otherwise. The high inside D
therefore marks phase 15. Otherwise the tape reaches pure
Thue–Morse growth after that pass and never marks. In either
case the phase-15 test occurs while the queue is nonempty.
[SplitActive](../../../Rule30/CompassBellCrestSplitActive.lean) proves
the negative runs reach queues of length 36·2^(h+1+k) for
every k. [SplitSeparate](../../../Rule30/CompassBellCrestSplitSeparate.lean)
proves nonregularity by counting the two state transformations
induced by U^m and D^m. Two equal pairs of transformations
would equate a true comparison with a tie at one common h.

## Installation and cost

The [raw parser](../../../Rule30/CompassBellCrestSplitDecode.lean)
inspects offsets 0, 2 and 3 in six-bit groups. Counting C
recovers h. The first run of U recovers m and the remaining
U count recovers n. No generated command is scanned.

Let F be a uniform bound on the number of commands to
the test for all operands at this h. It equals

    F = 15 + 36 Σ_{i<h} (3^(h−i) + 2·2^h + 2^i).

Set K = floor(F/10)+1. The right side uses only h and m.
It has 15(K+m) sites of periodic wall, the fixed 67 cells
of [Stone](../../../Rule30/CompassBellApertureSevenStone.lean),
then zeros except for a size marker at endAt(h). The
right exterior is blank. The bare pulse arrives at tick
A = 70(K+m). The left side uses only h and n. It has
B = 70(K+n) ticks of the [seven-phase rail](../seven_socket/README.md)
and then locks. This **one inverse-prepared cutoff** is
an external resource. It occupies 6B initial cells followed
outwards by an alternating exterior. The total patch length
is 6B + endAt(h), which is O(3^h), linear in the source length.
The straightforward inverse calculation uses quadratic time.

The result follows from arrival strictly before closure.
At equality the lock wins. [Input.intervene](../../../Rule30/CompassBellCrestSplitControl.lean)
proves that at A−1 the sites −1 through 2 read b100 on
both true and tied comparisons, with b the actual tape head.
Rule 30 gives 01 on the central two sites exactly for b = 1.

[SplitTiming](../../../Rule30/CompassBellCrestSplitTiming.lean) assigns
physical times to binary commands. The passive correspondence
uses J, the sum of the first h pass lengths plus 15, obtained
from the count recurrence. Command zero is at tick zero.
Before J, positive command j is at 7j+2. Beginning at J,
command j is at A+7(j−J). The installer and detector do not
use J. [Input.unique](../../../Rule30/CompassBellCrestSplitUnique.lean)
uses the outermost one to identify the input and elapsed time
from a live full row. The full source tape remains a passive
simulation relation. This construction neither generates a
general queue in physical storage nor proves universality.

## Reproduction

```sh
lake build Rule30.CompassBellCrestSplitEncoding
python -m research compass_bell_crest_split 1 1 2
python -m unittest discover -s tests -p test_compass_bell_crest_split.py
```

The example marks command 267 and first reads 01 at tick
2240. The replay runs a literal binary deque separately from
the ordinary Rule 30 orbit and checks the two head observations
at every visit. The finite negative replays supplement the
all-time proof in Lean.
