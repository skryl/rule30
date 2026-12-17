# Many live companions at one contact date

Import `Rule30.CompassBellApertureSevenSoundSlotFamily`. The main
statements are `Data.family`, `Data.positiveRun`, `Data.negativeRun`,
`Data.command` and `nonregular` in
`Rule30.Watched.Control.Seven.Edge.Sound.Transfer`.

For each m ≥ 1 and each balanced pair of m-bit wings, one positive
and m + 1 distinct negative tapes have the **same** contact time,
contact position, period, phase, marked command candidate, finite
data width and initial moving tap location. A fixed 13-tick rhythm
breaks on the positive tape. Every negative tape keeps the rhythm
forever while its moving tag computation keeps writing. A single
cell flip at the true generated mark silences all the receivers.
Flipping that cell on a negative tape induces a break. Neither edit
is part of the ordinary preparation or observation.

## Tapes and the actual computation

Write n = m − 1. Choose wings L and R of length m with a total of m
ones. Every m-bit L works with its complement. Append the following
four pieces to make a literal binary tape for SparseTag.

1. Use a 14-cell slot per bit of X = L ++ 1ᵖ ++ bᵐ ++ 1ᵐ⁻ᵖ ++ R.
   A one places a U frame. A zero leaves the slot blank. Here 0 ≤ p ≤ m.
2. Insert one D frame.
3. Use the same slot convention for the complement of X.
4. End with one E frame.

The positive tape b = 1 is independent of p. Changing b to 0
transfers m writes across D. Every position of X contributes an
actual U write on one side or the other. The input has 14(8m + 2)
bits. At the end of this pass the source reaches the ordinary Ratio
comparison on 3m versus m or 2m versus 2m. On the former the first
mark is generated at command K = Tide.index (4m) n, with payload
Ratio.payload n. On the latter every command is live and unmarked
and there are writes arbitrarily late. Taking m divisible by 2ᵈ
retains arbitrarily many complete generated halving rounds before
the odd case. The proof uses the literal source after the common
loading pass in `Data.after`.

The promise admits **no regular separator on the raw binary tapes**,
even on any positive multiple of the block length. At p = m, L = 1ᵐ
and R = 0ᵐ the runs of U and blank slots have lengths 3m, m, 3m, m
or 2m, 2m, 2m, 2m around the common frames. For any finite automaton,
`collision` chooses a common multiple stabilizing all four transitions.

## How the common date and tap are chosen

The encoder `code` takes the tape alone. Its timing projection `project`
overwrites two fixed 2m-slot intervals, filling the first with U and
the other with blanks. It uses only length to locate them. Let E
denote Queue.launch 0 on the actual tape and A the same operation
on the projection. The timing computation sees A for every member
of one family. It does not search for missing slots. The moving
computation receives E in full.

Let H = Queue.launch (3K) (Ratio.payload n), j = 3K + 1. For a
positive E = A. On a negative the difference E − A is

    2^(42(m+p)+22) · (1 + 2^42 + … + 2^(42(m−1))) · (2^(42(4m+1)) − 1).

Its odd part is 63 modulo 64, while H is divisible by 2^(3K).
Thus every negative enters a different rank with no nonempty
Queue parse at the candidate. These are actual misses.

The general theorem `Sound.Bank.realize` sets one moving tap high at
a common pivot H and to any requested Boolean vector at H plus
a finite list of positive offsets. The offsets need strictly
increasing 2-adic valuations v ≤ j − 4 and 2^(j+1) must divide 16H.
First age the reference by zero or 2ʲ to make the pivot high.
Select a multiplier 6929(1 + 16r) in descending order of v.
Increasing r by 2^(j−v−4) flips this probe because the added age
is an odd multiple of 2ʲ modulo 2^(j+1). The pivot and all higher
valuations stay unchanged. The complete loaded Queue table and
all tap positions survive. In this application every target is
low, the offsets are fixed by m and p, and both r and the initial
phase depend only on m.

Write P = 2³⁵ · 6929(1 + 16r), U = P(H − A), d = (P/533)A.
The selected tap starts at 40PH + 320. It reaches the plate at U.
One fixed westward receiver sees its first 13-tick break at
F = 130U + 961 + 1677·40d on a positive, then the first adjacent
00 on sites −32 and −31 at F + 98. This detector can test every
tick from zero with no date or phase input. At all receivers
533h cells farther west both events move later by 1677h ticks.
If 4h ≤ U they occur within the genuine marked command.

For fixed m, distinct positive inputs have distinct dates. At
every common time the region strictly above the moving tap still
determines the literal input, including the position p of a
missing run. See `Data.unique`, `Data.recover`, `Data.readback` and
`Data.distinct`.

## Scope and reproduction

The physical queue uses Extended.prog, changing only the marked
appendant to reserve enough time. Its states copy the original
program through the first mark or forever in the unmarked case.
`Data.moves` certifies the unique moves on that same orbit, and
`sim` checks the two-site detector against the original source.
The code uses a large finite fitted region, a size-dependent
calibration and a known candidate command and payload. This is a
promise family for one program. A detector for unrestricted
cyclic tag halting still needs a way to receive an unbounded
sequence of unknown candidate marks without that calibration.

Run `python -m research compass_bell_aperture_seven_sound_transfer 1100`.
The executable checks literal source histories, ranks, gaps and
the projection. Its smaller Rule 30 example realizes all 64
assignments at six offsets of one tap. The full trajectories
are verified in Lean.
