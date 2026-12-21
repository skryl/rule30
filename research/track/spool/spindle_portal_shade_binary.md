# A bank of quotient clocks on one Rule 30 orbit

[The two-bit receiver](spindle_portal_shade.md) emits one 30-tick
word per two input pulses. The next levels work without inserting
any further receivers. A prefix loaded with zeros at the start of
the 15-tick clock suffices for **any finite number of levels**.

Each level physically writes one bit of the number of complete
groups so far. A pulse reaching that level can also test whether
the input has ended at exactly this group boundary. The test
steers a subsequent Rule 30 update on the same orbit.

## An example with eight pulses

```sh
python -m research.track.spool.spindle_portal_shade_binary 101011011101
python -m unittest tests.python.track.test_track_spool_spindle_portal_shade_binary
```

The default selector counts ones. Use `--selector 1` to count zeros.
For the input above, the first clock starts at tick 6004 on a row
of 8,673 explicit sites with zeros outside. The AVX512 replay gives

| Level | Ray | Period | Complete groups | Stored bits | Aligned end | Actual target changes |
|---:|---:|---:|---:|---|---|---|
| 1 | 1 | 30 | 4 | 01010 | 00001 | 1→1 1→0 0→0 0→1 1→0 |
| 2 | 2 | 60 | 2 | 010 | 001 | 1→1 0→0 1→0 |
| 3 | 4 | 120 | 1 | 01 | 01 | 1→0 0→0 |
| 4 | 5 | 240 | 0 | 0 | 0 | 1→1 |

The aligned end column normalizes one fixed polarity per level. The
other columns give raw cells. The runner samples the same windows for
all assignments of a given width. The reporting code uses the known
input tally to show only the visits covered by the theorem.

## Loading the input

An input of n bits occupies n consecutive blocks of 713 sites at
sites −22, −735, −1448, … extending west. A one selects PLUS and
a zero selects MINUS. Each choice is a fixed word encoded in the
same launch phase. A selector at site −2 complements the choice of
which bits to count. The western preparation depends only on n and
the number of levels, so changing one bit only changes that record.
No count or quotient is supplied to the installer.

Let i be the number of selected bits. At tick `D = 64+495n`, cut
`N = 111+713n` starts issuing i copies of the chronological trit
word `U = 212002122121212`, followed by one of two markers. Ray j
is ordinary site `t−N−j` at absolute tick t. At tick D, prepared rays
0 through the desired maximum rank distance are zero. The first
one or two of those cells can already implement a serial adder.

## How a clock doubles

Run U for `2^k` pulses against an initially blank half-line. Define
`d(k)` as the first changed ray. It depends only on k. For k from
0 through 12 the distances are

```text
0, 1, 2, 4, 5, 8, 11, 12, 17, 22, 23, 26, 28
```

Write d for this distance and `L = 15·2^k` for the duration. At
the end of a group, every earlier ray has returned to zero and
ray d has toggled. This follows from the triangular Rule 30
update in moving coordinates. A difference at a given ray remains
there if the earlier rays agree. The same group can consequently
run again and again, even when the later tape has arbitrary data.

At the cut immediately before ray d the trit string has length L.
It is computed by starting with `2^k` copies of U and applying the
following transfer for each of the d earlier rays. Start that ray
with value zero. For each input trit q, emit 2 if the ray is high,
otherwise emit 1 for q equal to 2 and 0 in the other cases. Then
toggle the ray exactly if q is nonzero. The result is an actual
periodic signal crossing the cut, repeated for all `floor(i/2^k)`
complete groups. Longer periods occupy the same total physical time
for a given number of input pulses.

## Physical termination and action

For any k ≥ 1 and any m with `2^k·m ≤ i`, the group boundary is at
`B = D + L·m`. Ray d there is `s = m mod 2`. Earlier rays are zero.
Take `g = floor((d−1)/2)` and `T = B + g + 2`. The offset `g+2` is
strictly less than L.

At T, ray `2g` is the incoming bit

```text
e = (i == 2^k·m) XOR (g mod 2).
```

A continuing train begins its next pulse with trits 2,1. If it
ended on this boundary, the count is even and the marker begins
with 2,0. The first hot trit makes two adjacent highs. The second
trit sets a bit behind them, separated by a forced zero. It moves
at one site per tick through the cleared region. Its polarity
alternates. The same bit is visible in the cut trit by testing for
2 when d is odd, or for a nonzero trit when d is even.

At T, ray `2g+1` holds `s` for odd d and zero otherwise. Call this
value f. From T to T+1 the target on ray `2g+2` changes by XOR
with `e OR f`. For even d this writes directly to the addressed
rank. For odd d the stored digit can suppress the effect of the
incoming bit on the adjacent target.

Separate diagnostic runs change one cell. Flipping e alone changes
the target exactly if d is even or m is even. Flipping the rank
cell at any earlier tick preserves the signal on ray `2g` and
replaces s by its complement in the update formula. These edits
are never part of the normal operation.

## Cost and scope

With r levels, the row length is `112+713n+d(r)`, and
`r ≤ d(r) < 30·2^r`. The observation window is bounded by
`D + 15n + 15·2^r`. Taking r at most the base-two logarithm
of n therefore uses linear space and time in the Rule 30 run.
Computing the geometry and preparing the static row take at most
quadratic bit work. Each input record then has constant cost.
The controller and all rank updates are intrinsic. Reading the
table and deciding which visits the theorem covers are external.

At the last observed boundary, a nonzero partial group still
indicates continuation. When i is a multiple of `2^k`, the exact
end indication appears once inside the certified window. Nothing
here excludes later occurrences. There is no fixed stationary
halt detector, no resetting converter to the original clock and
no arbitrary program branching on all of these digits. The count
itself carries only logarithmically many bits in n.

## Lean map

The module prefix is `Rule30/TrackSpoolSpindlePortalShade`.

| Suffix | Main statements |
|---|---|
| Front | Blank prefix, leading pair and signal propagation |
| Binary, BinaryGroups | Rank bounds, return, toggle, repeated physical quotient words |
| BinaryTest, BinaryEarly | One-cell end indication, trit predicate and strict timing bound |
| BinaryBank | Shared finite source for arbitrary valid Restart scripts |
| BinaryField, BinaryCount | Independent physical records, total width and actual count |
| BinaryCarry, BinaryGate | Generated command and the one-tick update |
| BinaryCause | Exact one-cell diagnostic changes |
