# One oscillator installation, exponentially many break dates

Import `Rule30.ForwardLoomCadenceSimulation`. Namespace
`Rule30.ForwardLoom.Cadence` extends [Spark](FORWARD_LOOM_SPARK.md)
to prefixes that perform real appends. At length 18k the same
calibration supports at least 32^k different first losses at
stationary site 2, together with k live companions for each prefix.

## Input and actual writes

Use the same program (10, ε, ε, 01), U = 10 and V = 01.
Write k = n+1 and choose 0 ≤ j ≤ k.

* The first 8k bits are 2k blocks 0pqz. All p and q are free.
  Exactly k of the z bits are high, in any positions.
* The final 10k bits are U^(3k+j) V^(2k−j).

Every high z appends V. After the prefix the actual tape is
U^(3k+j) V^(3k−j), with k of those V newly written, and the
program is back at slot zero. At j=k the tape first empties
at command I = 32k − 4 popcount(k). For j<k both token types
keep returning forever. See `four`, `written`, `rest`, `earlier`,
`first`, `formula`, `permanent` and `classification`.

Even choosing exactly one z in each consecutive pair of blocks
leaves five free bits per pair. `many` embeds all 32^k choices
in one length with pairwise distinct ordinary contact times,
locations and first loss dates. No regular language separates the
cases, even with k restricted to multiples of any prescribed
positive integer. See `nonregular` and `hard`.

## What the installer does

For each length choose the panel, the raw period 16M, the total
opening date T and its geometry once. The rate M is 2145 times
a [Dial](FORWARD_LOOM_DIAL.md) factor. It is one modulo sixteen
to preserve the local empty test and a multiple of 143 to preserve
the phase of the western wall. As in Spark it uses k reference
dates for rejecting the other admitted suffixes.

Let W be the 8k-bit prefix and v the 10k-bit suffix. Build one
board for v by the fixed recipe with the raw offset
2^(24k) body(v). Independently W contributes only its raw rank
through D = 16M launch(0,W). The actual encoded row is

    x(i) = run(board(v), D)(i+D).

All choices of W for one v are therefore ordinary later frames
of one and the same preinstalled board. There is no need to set
a new opening or determine where W writes. In particular the
installer does not test the promise on z. The finite data interval
starts at 9 and has length fixed by k, with a period-143 western
tail and blank east. `reverse` recovers both raw operands with
one zero-age reader at that length, and `faithful` proves physical
distinguishability.

## The event

| Quantity | Ordinary tick or site |
| --- | --- |
| Prepared opening T | 16M (2^(3I) − 2^(24k) body(U^(4k) V^k)) |
| Empty cell tick | T − D |
| Empty cell site | 159 + 104T − D |
| First missing high at site 2 | 314 + 209T − 3D |
| First spatial 0011 on −2 through 1 | 315 + 209T − 3D |

The clock at site 2 repeats 01111011111 through the tick before
the loss. The test only needs a high eleven ticks ago and a low
now. Live inputs have this exact least-period-eleven rhythm for
all time. Use `correct`, `date`, `word`, `rhythm`, `periodic` and
`shape`. `raw`, `history`, `clearCell`, `genuine` and `initialized`
tie the opening to the terminal empty cell of the actual raw
Queue and to positive-duration simulation steps. On every negative
the scheduled contact is strictly inside a real wait, after all
raw input and all prefix writes have been consumed. It parses a
singleton 1 at an unrelated address congruent to one modulo three.
See `crossing`, `ghost` and `unaligned`.

As a separate diagnostic, flipping the terminal cell alone at
contact removes every empty parse and restores the original clock
rhythm permanently. See `one`, `erased` and `veto`.

This is a promise construction. All admitted prefixes write the
same final sequence of k copies of V and have the same length.
The suffix controls the verdict. The installer knows the positive
command count and uses one fixed absolute opening. Prefix variation
selects a position along the prepared orbit. It does not solve the
general problem of locating an unknown command. The moving Queue
parser stays external. The oscillator is a physical Rule 30 column.
