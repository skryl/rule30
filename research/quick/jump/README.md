# Remote two-input gates with an exact stationary report

For every distance parameter n ≥ 0 and every two-input Boolean function
g, there is a finite Rule 30 layout with the following properties.

* Its two input cells are at 934+15n and 936+15n. They contain the raw
  bits a and b. Changing either bit leaves every other cell unchanged.
* Two fixed detectors read sites −30 through 8. Exactly one of them
  fires, exactly once, at tick 4259+70n. It gives g(a,b).
* The report is a live instruction. The physical processor responds to
  its result after either 8 or 16 ticks. The branches finish at tick 24
  relative to the report. Editing one cell at relative tick 3 chooses
  either branch.
* A ten-tick controller then computes NAND indefinitely. The entire
  input, including an arbitrary finite suffix, remains distinguishable
  in the physical right half after any number of its passes.

The left tail has period 155. The right tail is zero. Both tails are
common to all functions, distances, inputs and suffixes. The clock
change is prepared in the initial row and depends on the distance.
Every unedited assertion applies to a free run of Rule 30.

## Transmitter

Let D = 4242+70n. On sites 1 through D+25, repeat the tile 0x2887
with the low bit at sites divisible by 15. XOR a patch into this
background starting at site 915+15n. Use the least significant bit
at the left. The two data cells are offsets 19 and 21. At both offsets
the initial XOR gives zero, so the raw inputs can be set directly.

Number functions by their four-bit truth table, least significant
bit first in order (0,0), (1,0), (0,1), (1,1). For f = min(g,15−g),
the patch precedes the data and is specified by this table.

| f | Patch before entering a,b | Truth table for pulse |
| ---: | ---: | ---: |
| 0 | 0x120d15 | 15 |
| 1 | 0x13d0f7 | 14 |
| 2 | 0x511a78 | 13 |
| 3 | 0x527d37 | 12 |
| 4 | 0x42cf22 | 11 |
| 5 | 0x5212ea | 10 |
| 6 | 0x177d37 | 6 |
| 7 | 0x01b178 | 7 |

Starting at site D+26, append a freely chosen word. The encoding
appends one more set bit as a length marker. All later cells are zero.
The timing theorem also holds for an arbitrary natural number here.

The [wave proof](../wave/README.md) puts every one of the 32 choices
into a verified cycle after at most 889 ticks. The leading edge
advances 15 cells to the left every 70 ticks. The sender encodes
its answer by the time of arrival. At tick D, cells 1 through 25
hold 0x1a52ae3 for a pulse and 0x21d443 otherwise. Before tick D
the eight cells 1 through 8 never contain either report payload.

## Receiver and a fixed infinite tail

The receiver uses a sequence of prescribed boundary pairs.
A pair (c,q) requests site 0 equal to c, with site 1 equal to q if
c is low. When c is high the second entry is irrelevant. Given the
next left half y, ordered from site 0 out to the left, recover the
preceding half z by setting z₀ = c and using q for z₋₁, then applying

    zⱼ₊₁ = yⱼ XOR (zⱼ OR zⱼ₋₁).

This follows by solving the Rule 30 equation for its left input.
At each tick the proof checks that the actual right half satisfies
the masked request for every relevant input.

| Start | Length | Site 0 | Masked site 1 |
| --- | ---: | --- | --- |
| 0 | D | repeat 1111110 | 0 |
| D, positive | 12 | 0xc30 | 0xfff |
| D, negative | 12 | 0xc14 | 0xfd7 |
| D+12 | 36 | repeat 11101111 | 0 |
| D+48 | forever | repeat 1111111110 | 0 |

Use positive polarity if the pulse truth table equals g. Otherwise
use negative polarity. The hexadecimal words again run low bit first.
To construct the initial left half, start at tick D+48 in phase zero
of the ten-tick controller and apply the finite requests backwards.
The first pair of the controller’s temporal columns is
(511,341). The next pair after (c,d) is

    (rotateRight10(c,1) XOR (c OR d), c).

The pairs repeat after 155 columns. The first component at bit zero
gives the initial phase of each column. The theorem Decade.fixed
shows that every two arbitrary inverse steps rejoin this periodic
rail after at most 31 more cells. Thus the common tail starts by site
−(66495+1085n), inclusive, counting toward the left.

## Reporting and continuing

For output r, the detector reads the phase-one left word of the
eight-tick processor at sites −30 through 0. At sites 1 through 8 it
requires 28 for false and 120 for true, least significant bit first.
From tick D+12 onward the left word forces low ticks at offsets
6, 14, 22 and 30 from any candidate report. The only possible start
is tick D+17. It is also the selected instruction with cells 3 and 4
holding (¬r, true).

| Relative tick | Physical effect |
| ---: | --- |
| 3 | Site 2 contains r |
| 7 | Sites 1 and 2 both contain r |
| h | Sites 3 and 4 both contain r at the next active NAND |
| h+7 | Sites 1 and 2 both contain ¬r |
| 24 | Next instruction on both paths |

Here h = 8 for true and h = 16 for false. There are no extra
active instruction reports between those listed at 0, h and 24.
Replacing site 2 at tick 3 by v gives the corresponding copies,
second inputs, second outputs and timing with v in place of r.

The ten-tick controller begins at D+48. For every k ≥ 1 let s be
D+48+10k. The NAND of sites 3 and 4 at s+1 appears at site 2 at s+7.
At s+8 site 2 still holds the result and site 1 holds its complement.
The right half at D+48+10k distinguishes the two input bits and all
suffixes, for every k ≥ 0. Its last set site is
2D+74+length(suffix)+10k.

## Verification

The main namespace is Rule30.Quick.Seven.Jump.
Import Rule30.QuickJumpLayout. Theorems raw, after, tail and encoded
give the layouts. Theorems computes, detects, branches, endless,
extent and recover give the physical claims. The executable replay

    python3 -m research quick_jump --block 7 --suffix 0xabcdef12345 --passes 109

checks 64 ordinary runs, 128 latch choices and 109 later NANDs per run.
It uses entire past light cones. The Lean proofs quantify over all
distances and all later times.

This computes a single remote truth table followed by an adaptive
response and ongoing local operations. The distance and the scheduled
clock change are chosen in advance. The proof does not construct
an unbounded sequence of programmable gates or a halting simulation.
