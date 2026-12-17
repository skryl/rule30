# Dilation

A single [Bars](../bars/README.md) installation now serves every
assignment of the b timing flags on the same grid. To change the flags,
advance that same row by a number of ordinary Rule 30 ticks determined
by the input syntax. The number of ticks is independent of the grid
contents, the generated payload and the first marked command.

Across the 2^b assignments the source has b+1 distinct first marked
command indices. The corresponding moving ray reaches one absolute site
at 2^b distinct times. From that contact onward **every cell on every
subsequent row agrees** across these assignments of the flags. Thus
the physical latency from the contact to the first missing pulse is
constant. In particular a later marked command produces a later
physical loss. The local detector is the same site 2 oscillator,
with primitive rhythm 01111011111 and independent spatial check
0011 at sites −2 through 1 one tick after the loss.

The price of identical future histories is a flag-dependent raw Queue
period. The ordinary Rule 30 update and stationary 11-cycle are fixed.
The common all-high reference still uses a prepared launch.

## One example

For n = 1 and b = 2 the raw length is 3164 bits. The marked runs have
these zero-based command indices.

| Flags | First command | Raw period | Bits in the extra forward shift |
|---|---:|---:|---:|
| 00 | 4959 | 2^448 | 9940 |
| 01 | 5029 | 2^238 | 9730 |
| 10 | 5029 | 2^238 | 9730 |
| 11 | 5099 | 2^28 | 0 |

The four contact times have 15,778 bits each. The four first losses
have 6,995,716 bits each. The same high unmarked grid passes the
first comparison and fails the second under all four assignments.
Its oscillator keeps the stated rhythm forever. Editing either
operand at the second comparison restores both reports.

## What the input does

Each high mode contributes five ordinary high bars, each U D U D.
Each low mode contributes five shorter Z D D blocks. Move five
unused Z frames per low mode to the end, after the entire Square
grid. U, D and Z denote 14-bit frames whose only highs are at seven,
at one, or absent respectively. Reading site seven of each successive
block and advancing 280 or 210 positions recovers the flags.

Every high mode writes ten extra U tokens in the first pass. The
source reads all ten at phase zero in the next generation. Deleting
the extra Z frames from a low mode and appending them after the grid
changes no first-pass output or total length. Hence all generated
states agree with the corresponding ordinary Bars tape of five
copies per flag. Changing a low to a high adds exactly 70 source
commands before the first mark. The marked payload is unchanged.

## Common orbit

Write f for the all-high prefix, p for the actual prefix, w for the
grid and z for the suffix of blank frames. Let L be the common length
and E(v) be launch(0,v), one plus the integer with octal digits 4 or
6 starting from the low end. With u the number of low modes, put

    k = 3 |z| = 210 u
    P = 2^28
    δ = 2^k E(p) + 2^(3L) (E(z) − 1) − E(f).

The exact rank identity is E(f w) + δ = 2^k E(p w z). We have δ ≥ 0,
and 11 divides δ because each tile is repeated five times and each
associated five-term geometric sum is zero modulo eleven. Install the
Bars reference for f w, then run Pδ ordinary ticks before time zero.
This adds a whole number of oscillator cycles. Read the raw Queue
with period P·2^k. The same literal program header is valid.

A raw tap j now reads the reference tap k+j, translated by Pδ.
The common reference has first marked command J₀ and the actual
positive input has J = J₀ − 70u. Thus k+3J+1 = 3J₀+1. The rank
identity gives the dates exactly, with t₀ and s₀ the all-high
reference contact and first loss.

    t = t₀ − Pδ
    s = s₀ − Pδ

The same formula for t applies to the attempted contact of an
unmarked grid. No nonempty tape parses there. Every negative has
arbitrarily late literal appends, never reports a raw mark, and
retains the oscillator and spatial silence forever.

The first loss date recovers all flags. Calculate δ = (s₀−s)/P,
add it to the all-high positive initial rank, divide out all
powers of two, subtract one and recover the octal tape digits.
The self-delimiting prefix determines the flags.

## Why the period changes

For any two Fast clocks, write their periods as 2^r times an odd
factor and 2^s times an odd factor. If two tap histories j and l
agree on their moving rays forever after strobe contacts, then

    r + j = s + l.

At the larger dyadic order, take a common time multiplying by
both odd factors. The tap of larger order flips and the other
remains fixed. This proves the constraint by contradiction. It
needs neither a blank eastern tail nor equal initial rows. In
particular equal periods and identical future moving histories
force equal tap indices. Dilation meets this constraint exactly.

## Causal tests and remaining preparation

The all-high reference supplies a single set of physical sites,
comparison windows and a single control grid for all mode words.
For any required number of veto trials there is a size with that
many distinct high unmarked grids. Each such grid uses the very
same fault and dormant variant across all flag assignments. Its
prior 19-cell windows coincide with those of any positive assignment.
At its veto the entire lower half-line through the register differs
in one cell. Only at this trial can a single operand edit restore
both reports. A separate low companion passes every comparison.
Editing its contact restores both reports. In a positive, flipping
the generated moving tap erases the mark there and silences both
detectors forever. Flipping either operand at any later trial
also silences both forever.

The all-high Bars reference still requires the positive reference
formula at that size, a large phase and wire scan and inverse
steering for the grid. Those choices and the prepared command
are common across the flags. The additional forward evolution is
exact but can be astronomically long. This does not solve autonomous
detection on an arbitrary sequence of unscheduled commands.

## Checks

Import `Rule30.WatchHeadCanalDilationResult`. In
`Rule30.SparseTag.Square.Dilation` use `balance`, `cycles`, `shared`,
`active`, `consume`, `generatedFirst`, `advancing`, `works`, `continuing`,
`initialized`, `positiveEdits`, `erased`, `onlyRestore`, `prior`, `single`,
`uniformSize`, `nonregular`, `dates`, `distinct`, `inverse`, `recoverBreak`,
`Rigidity.moving`, `Rigidity.fixed` and `conserved`.

    python -m research watch_head_canal_dilation
    python -m unittest discover -s tests -p test_watch_head_canal_dilation.py

Python checks the source and the exact large integer dates. Lean
checks the full Rule 30 histories and all-time statements.
