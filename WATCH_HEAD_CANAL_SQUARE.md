# Square · a broken clock after unbounded generated passes

A single stationary site distinguishes a real first generated
mark from unparsed high contacts on the same Queue schedule. The
[Pivot](WATCH_HEAD_CANAL_PIVOT.md) installation now handles a raw
tape family **with no regular separator, even when restricted to
those high contacts**.

More quantitatively, choose any integers B, r and M ≥ 1. Put

    d = M! · 2^r · (8B + M + 1)
    n = d − 1
    input length L = 14(23d³ + 2).

At that length the marked tape completes at least 3r+1 generated
halving passes before its first mark. There are at least B distinct
physical comparison positions that individually veto high contacts
from different unmarked inputs. For **every** deterministic scanner
of at most M states, all these inputs and the marked tape induce
the same state transition from every starting state. Its transition
table may even be chosen after seeing L. Here a scanner reads the
original raw tape once from left to right with a fixed transition
for each bit.

The result concerns finite-state recognition of the raw tape.
The installer can compute indices from length, read raw bits by
index and prepare a long finite strip. The theorem imposes no
finite-state bound on that computation.

## What the physical rows do

On all allowed inputs the Queue period is 2^28. The reference
phase, moving ray q, contact tick t, every comparison time and
location, and potential loss date are fixed for each length.

* On the marked tape the actual contact high is part of the first
  marked Queue parse. The first missing high of `01111011111` at
  site 2 is followed one tick later by the first `0011` at −2..1.
* Every negative continues writing forever and keeps precisely
  the original period 11 at site 2. No spatial alarm ever occurs.
* At least ⌈n/8⌉ different later positions have unmarked witnesses
  that send a high with no nonempty parsed tape at that date.
  Every prior 19-cell local trial word is identical to the marked
  run. At the critical trial, just one literal cell differs in
  the entire western half through the register. Changing either
  operand restores both events. An edit at any other trial leaves
  the oscillator intact forever.
* One real negative sends a low while every comparison agrees.
  Changing just its contact cell causes a report. On the marked
  run, changing either the generated head or either operand of
  any one trial prevents every report forever.

Each intervention is a separate diagnostic run. All ordinary
evolutions use only Rule 30 after installation.

## The raw family

Let d=n+1 for any n≥0. Each of U, D and E is a 14-bit frame
with one high at position 7, 1 and 10 respectively, counting from
zero. Z₀ is a blank frame. Z₁ has a high only at position 6.
Both Z frames write nothing in the fixed SparseTag program.

    W  = Z₁^d U^d Z₀^d
    Vb = Z₁^d Zb^d Z₀^d
    F  = W^(2d) V₀^d
    Sb = W^d Vb^d V₀^d

The marked tape and the ordinary negative at i<n, b in {0,1} are

    F^d                  W^(4d²)            D U^(2d³) E
    F^i Sb F^(n−i)       Vb^(4d²−d) W^d     D U^(2d³) E.

There are also n+1 open negatives. Replace E by Z₀ in the marked
template or in any ordinary negative with b=0. The whole promise
is fixed independently of the alignment scan.

Writing m=2d³, the marked template generates the seven-bit token
sequence U^(3m) D U^m E on its first pass. The ordinary negatives
generate equal arms of m each. The positives complete exactly
1+3v₂(d) simultaneous halvings, where v₂ counts factors of two.
For each j through this bound the theorem `generatedAt` locates
the actual parsed state with arms 3k and k, k=m/2^j, at command

    L + 56(m−k) + 14j.

Once k is odd, the first marked command follows another
7(4k+2)+14k+3 steps later. Negative equal arms stay live.
The open tapes contain no terminal E and also remain productive.

## Why the raw finite-state test fails

If d is a sufficiently large multiple of M!, every positive
multiple of d copies of a word induces the same state transition
on all M states. Iterating any word from any state enters a cycle
within M steps, with period at most M. Consequently V₁ and V₀
have the same effect. So do Sb and F. In the reserve the extra
Vb copies merge with the previous V₀ run, while enough copies of W
remain on both branches. All ordinary faults therefore collide
with the intact tape, including every fault found by the phase
scan. The proof requires neither randomness nor a statistical
assumption about the observed column.

## Installation and remaining gap

On every replaced U the changed offset 7 contributes eight times
a power of two to the raw launch deficit. The optional high at
offset 6 reduces this to seven times that same power. Summing over
all replacements preserves the ratio. The [Octet](WATCH_HEAD_CANAL_OCTET.md)
averaging and [Pivot](WATCH_HEAD_CANAL_PIVOT.md) backward scan
therefore apply. The latter chooses one right-hand operand to
read the E bit, or no rewiring. Both scans depend on length only.
They cost up to a full complementary column period and an additional
half-period of reference epochs in terminator-sized steps.

The first pair is 11. At trial i+1 the left operand is the literal
bit at offset 7 of frame 9id²+3d²+d. The right operand is offset 7
of frame 21d³+1+i except for the possible E wire. At trial j the
register is at q+t−7j at time t+9j. Its first operand site becomes
the next register nine ticks later. The stationary site 2 runs
throughout. The [Duplex](WATCH_HEAD_CANAL_DUPLEX.md) inverse strip
prepares the western panel. The offered input contributes its raw
launch rank and these literal bits. It supplies no controller
updates after tick zero.

This remains a prepared candidate date calculated from the known
intact formula for each length. The later trials compare literals.
There is no general autonomous search here for the first marked
command of an arbitrary Queue.

## Checks

Import `Rule30.WatchHeadCanalSquareAdvice`. The main results are
`Rule30.SparseTag.Square.generatedAt`, `Square.depth` and, under
`Rule30.SparseTag.Square.Pivot`, `uniformSize`, `afterLength`,
`lengthwise`, `impossible`, `nonregular`, `spatial`, `works`,
`positiveEdits`, `continuing`, `primary`, `prior` and `single`.

    python watch_head_canal_square.py
    python -m unittest discover -s tests -p test_watch_head_canal_square.py

At n=3 the actual positive source has length 20636 and completes
seven halving passes. It first marks at command 27905. The tests
run every two-state transition table from both starting states
against all six ordinary negatives. A separate short sender replays
the actual Rule 30 comparisons and detectors with affordable
coordinates. The full-scale coupling, diagnostics and infinite
silence are proved in Lean.
