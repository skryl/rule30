# Bars

One raw period, one absolute site for every generated contact, and one
stationary oscillator now support **b+1 different first marked source
commands at the same input length**, for arbitrary b. The b independent
bits are active Queue writers. Their 2^b assignments give distinct
ordinary contact times and distinct first missing pulses. The missing
pulse date recovers all b bits by arithmetic.

The comparison with [Offset](WATCH_HEAD_CANAL_OFFSET.md) is useful.
Its flags only affected the orbit origin. Here a high flag writes two
extra U tokens. The Queue reads both in the next generation. They
increase the index of the first marked command by fourteen. The marked
tape itself is identical for every flag assignment.

One set of later veto trials works for all these dates. The set can
be arbitrarily large even at lengths where no prescribed finite-state
bound can separate the positive inputs from the unmarked high decoys.
The first mark is a phase-three high in the 14-phase SparseTag program.

## Example

Prepend two 56-bit bars to each [Square](WATCH_HEAD_CANAL_SQUARE.md)
tape at n = 1. All resulting inputs have length 2716. These are the
four marked trajectories.

| Flags | First marked command, zero-based | Installation correction in strobes | Bits in ordinary contact time |
|---|---:|---:|---:|
| 00 | 3839 | 55 | 11662 |
| 01 | 3853 | 8712 | 11704 |
| 10 | 3853 | 10109 | 11704 |
| 11 | 3867 | 9856 | 11746 |

Each positive first-loss time has 6,005,188 bits. At each date there
is at least one genuine unmarked input with the same high contact.
It passes the first comparison and fails the second. Editing either
operand at that second trial restores the alarm. The unedited
oscillator on that input keeps its exact 11-tick rhythm forever.

## Active timing data

A low bar consists of four raw 14-bit frames Z D Z D. A high bar
uses U D U D. Here Z is blank, D has its high at offset one and U
at seven. The two changed bits are at offsets 7 and 35 in the raw
bar. The first pass writes DD or UDUD. On the next pass the two
extra U tokens hit phase zero and erase, while D writes D in either
half-cycle. Both forms leave DD. These DD pairs survive every later
halving pass without changing its parity.

Write h for the number of high bars and r for the number of generated
halvings in Square. With i the Square first marked command, the new
index is

    J = i + 56b + 14b(r+2) + 14h.

The total raw length is L = 56b + 14(23(n+1)³+2). Let Y be the
Square marked payload with b extra DD pairs immediately after its
first four bits. For the all-good grid with these bars, let E be
the initial launch rank. The true ordinary contact date is

    P = 2^28
    A = launch(3J, Y) − E
    t = P A.

Larger h gives a strictly later genuine contact. Even equal-weight
flag strings with the same J have different launch ranks and
different elapsed times. On each damaged grid or missing terminator
the same flag-dependent contact is attempted. None of these unmarked
inputs admits a nonempty raw parse at its attempted contact. They
continue making actual nonempty appends indefinitely.

## Fixed physical site and timing

The stationary column at site 2 follows the primitive rhythm
01111011111. Its first missing high on a positive is followed one
tick later by the first spatial 0011 at sites −2 through 1. Both
tests are local. Neither takes a date or phase from the Queue.

The [Duplex](WATCH_HEAD_CANAL_DUPLEX.md) installer reaches site
264 + 943K + u at its prepared time u. Choose the following
correction, always fewer than 10373 strobes.

    c = 11 ((600 A) mod 943)
    u = P(A+c)
    B = Duel.budget(L) + 10373 P + n + 2
    K = 2B − u/943.

The correction makes u divisible by 943. The physical board is the
inverse installation at launch rank reduced by c, followed by Pc
ordinary steps before tick zero. Pc is a multiple of eleven. At
tick zero the Queue has the exact supplied rank, all flags have the
same oscillator phase, and at tick t the real moving head tap
reaches the fixed absolute site **264 + 1886B**. Trial k starts at
that site minus 7k and at time t + 9k. Its lower operand becomes
the next register at the identical site nine ticks later.

The padded comparison count K−u varies. A larger h therefore gives
an earlier first loss despite the later generated contact. Its
exact date is s = 1881K + 523 − Pc. From the date alone at fixed
dimensions, the decoder computes

    V = 943 (3762B + 523 − s) / P = 1881A + 2824c.

When b is positive the first seven raw bits are zero. Hence
A + 1198373 is a multiple of 2^21. The decoder recovers c directly.

    c = (25249 ((V + 1881·1198373) div 8)) mod 2^18.

This uses 25249·353 = 1 + 34·2^18. Now A follows by subtraction
and division. The low 3L bits of −A−1 are the original octal tape
digits. Bit 22 of each successive 168-bit bar field is the flag.
No simulation or enumeration of possible flag strings is needed.

## Causality and separation

On any positive, flipping the generated moving tap at the contact
erases the mark there and silences both detectors forever. The same
permanent veto follows from flipping either physical operand at any
one trial. Conversely, an open low companion passes every comparison.
Flipping its contact restores both reports.

For each tested h, the scan uses the ordinary dyadic head column at
address 3J+1. Omitting the common low 168b bits of the launch
differences reduces the two defect gaps to the original seven-step
and eight-step pair. Optimize the [Octet](WATCH_HEAD_CANAL_OCTET.md)
phase only on positions retained at earlier values of h. Each round
keeps at least one eighth of them. The backward complementary scan
retains those positions while selecting the unmarked low companion.
After b+1 rounds at least n/8^(b+1) distinct veto positions remain,
with the same set valid for all flags. The choice between the two
unmarked variants at each position can depend on h.

At each such trial the preceding 19-cell comparison windows agree
with the positive ones. At the veto the complete western half
through the register differs in one cell. Editing either operand
there restores both alarms. Every other single operand edit leaves
the oscillator intact forever. Square's finite-state collisions
remain valid because the same bar prefix is processed on both sides.
The scanner can be chosen even after the length and flags are known.

## Preparation and scope

The phase and wire table can be prepared once per n and b, with one
entry per possible count h. It uses very large complementary-column
scans. Installation counts the active flags, uses the explicit
positive reference formula above and the raw launch rank, selects
the associated phase and wire, steers the western panel backward,
then runs the short whole-cycle correction. The input contributes
the literal comparison bits. There is no test of which grid passed,
no supplied verdict and no intervention after installation.

This still prepares one candidate command per flag count. The
comparisons after the generated contact are literal cell tests.
A single installation sensing arbitrary successive moving Queue
heads without this preparation remains open.

## Checks

Import `Rule30.WatchHeadCanalBarsDecode`. In the namespace
`Rule30.SparseTag.Square.Bars` use `active`, `consumed`, `generated`,
`generatedFirst`, `advancing`, `works`, `dates`, `distinct`, `inverse`,
`recoverBreak`, `positiveEdits`, `erased`, `onlyRestore`, `continuing`,
`prior`, `single`, `highDecoy`, `uniformSize` and `nonregular`.

    python watch_head_canal_bars.py
    python -m unittest discover -s tests -p test_watch_head_canal_bars.py

The Python example checks the literal source and actual large
integer dates, with a separate short sender for direct physical
replay. Lean proves the full physical histories and unbounded
negative silence.
