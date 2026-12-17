# A 13-tick oscillator detects true exhaustion on a population test

Use any finite binary data word w, including the empty word.
An eight-command cyclic tag program loads one symbol per set bit,
plus two fixed symbols. The queue empties exactly when

    k = 2 + the number of ones in w

is a power of two. A 13-tick oscillator loses its rhythm exactly
in that case. The first adjacent **00 at absolute sites −32 and
−31** follows the break by 98 ticks. Either pattern test can run
from tick zero with no timing input. Negative words sustain both
rhythms forever while the queue keeps writing.

**The trigger is the cell carrying the first actual empty tape.**
On a separate copy, inverting this cell at contact removes every
empty parse at that instant and prevents all the breaks. On every
negative input the candidate instead falls strictly inside the
wait for a real command consuming a generated one and writing
another 1000. It has no simultaneous parse at any address. A
one-cell flip there produces the break.

Import `Rule30.CompassBellApertureSevenSoundPowerFamily` and use
`Rule30.Watched.Control.Seven.Edge.Sound.Population`. Begin with
`family`, `positiveRun`, `negativeRun`, `crossing`, `initialized`
and `sound`.

## Literal program and input

A = 1000, D = 00100000, B = 0. The table on a one is as follows.
Every command consumes one cell. A zero appends nothing.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Appendant | empty | A | D | empty | A | A | B | empty |

Use slot(b) = 0000b000 and write two slot(1) blocks, one slot
per data bit, then D. The length is N = 8(|w| + 3). Only one
literal tape cell varies per data bit. The fitted Rule 30 patch
itself can vary at many sites.

The first N commands end at phase zero on Aᵏ D. In a normal pass
the first A disappears and the second writes A, alternating to the
delimiter. An even population writes D and halves. An odd population
2r+1 writes B and leaves Aʳ B starting at phase four. If r = 0,
B is the last cell and the tape empties. Otherwise the next pass
keeps the first A and then every other A. B advances the phase to
one or five. In either phase every A writes A permanently.

The proofs are `loading`, `drained`, `safe`, `decision` and
`recurrent`. For k = 2ˡ the true first empty command is

    N + 8k + 8l + 5.

At length six there are already three different empty command
counts. The third column is a candidate, also on a negative.

| w | k | Candidate command | What the receiver meets |
|---|---:|---:|---|
| 000000 | 2 | 101 | First empty tape |
| 110000 | 4 | 125 | First empty tape |
| 001111 | 6 | 165 | Wait for command 161 on tape 1000 |
| 111111 | 8 | 165 | First empty tape |

At length n there are ⌊log₂(n+2)⌋ possible first empty counts.
See `atSize` and `different`. Distinct data words of equal length
even have distinct contact times and prospective first break times
by `separate`. The distinction between hearing and silence is
nonregular on both the data and the raw tapes. For any finite scanner
and any sufficiently high bracket there are two words of equal
length in that same bracket that it confuses. See `Language.collision`,
`Language.hard` and `Language.rawHard`.

## What the installer computes

The installer knows k from the first pass. It takes the bracket
2ᵈ < k ≤ M = 2^(d+1) and uses just one candidate command

    I = N + 8M + 8(d+1) + 5.

Write R(a) = Queue.launch(3N, Aᵃ D), E = Queue.launch(0, raw w)
and H = 2^(3I). The common strobe period at data length n is P.
The contact tick is

    U = P · (R(k) − E) + P · (H − R(M)).

The first term is the duration of the actual loading pass on this
board. The second term is a fixed additional wait for the entire
bracket. When k = M the contact is exactly the first empty command.
For k < M the current rank is H − R(M) + R(k). Its first set bit
is at position v = 3N + 12k + 1 and its next five bits are all set.
This rules out even an unaligned parse. The source at contact is
already in the permanent copying regime. If the current tape is
Aʳ, the command began at I − 4r. Its launch rank is below 3H/4
and its successor's exceeds 2H. The candidate falls between them.

Each legal command i through I has a calibrated cell on moving tap
3i+2. Its raw physical value is high exactly on exhaustion. The
base clock uses the [Spark calibration](../../forward_loom/spark/README.md)
through the highest possible I. A single period multiplier
6929(1 + 16m) preserves all these legal readings and simultaneously
sets every false candidate low. This includes **different tap
indices** in one calibration. For a miss at tap j = 3I+2, the
correction bit of m is j − v − 4. These bit positions are distinct
within a bracket and occupy disjoint intervals across brackets.
Processing them from low to high cannot undo an earlier correction.
See `Sound.Voices.sound`, `complete`, `installed` and `calibrated`.

For a fixed n the program, calibration, data width, selected moving
ray and detector locations are the same. The rightmost one aligns a
zero-age reader with the literal input. `original` needs neither k
nor d. `readback` proves that the data remain distinguishable at
every common time strictly above the selected ray. `rawMoves`
certifies the positive and unique raw transitions. `history` and
`prior` identify the calibrated cells before contact. The formal
simulation uses ordinary empty-tape halting and the stationary
two-site alarm on the same physical orbit.

## What changes the readout

The first phase break on sites −3 through 0 replaces 0011 with
0010. If the selected ray starts at q then the contact cell is at
q + U. Put J equal to the highest possible I at this length,
T = 2P·2^(3J) and s = (T − U)/533. The first break is at

    F = 130U + 961 + 1677·40s.

A receiver 533a sites farther west has its break at F + 1677a.
The flip at contact controls all these receivers at once.

There is also a one-tick-earlier diagnostic. At U − 1 read the cell
directly beneath the contact in the time diagram. If high, flip its
western neighbor. If low, flip its eastern neighbor. Either choice
toggles the contact and preserves the entire western preparation.
It vetoes the empty parse at the given command and keeps the
positive oscillators in phase forever. It makes a negative ring.
See `nearFlip`, `gone`, `earlyVeto` and `earlyTrigger`. Separately,
`erasedEarly` proves that a flip on the moving ray at **any** earlier
tick removes all empty parses at U. That last result concerns the
parser alone. It makes no claim of restored rhythm for an arbitrary
early intervention.

## Scope and replay

This is a fixed decidable program on all framed data. Counting the
first writes and identifying their bracket supplies substantial
information. Calibration and inverse placement also take a very
large finite amount of computation. The setup still selects one
contact, and the proof does not cover arbitrary unframed tapes,
unrestricted cyclic tag programs or a receiver searching an
unbounded sequence of unknown trial times.

    python -m research compass_bell_aperture_seven_sound_population 000000 110000 001111 111111
    python -m unittest discover -s tests -p '*sound_population*'

The executable checks the actual source commands and rank arithmetic.
Its smaller Rule 30 example realizes all 64 assignments of six bits
across five moving taps. Lean proves the full physical claims.
