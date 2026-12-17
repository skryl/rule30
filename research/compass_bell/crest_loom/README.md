# Loom

Loom uses Fold's eight ordinary binary cyclic tag appendants and its
mark at phase 5. It gives every operand assignment of the same public
dimensions exactly the same candidate times. Every nonconstant
comparison input is one bit of the original binary tape or its negation.
The alarm remains the stationary nine-cell word on sites −11 through −3.

## Input

Choose any width h and any list of N pairs of unsigned h-bit integers.
Group the source tape into blocks of eight commands. The first h groups
are all zero and disappear when consumed. They declare the public width.
Each pair occupies the same number of groups. A single P ends the tape.

Use D = 0010, U = 1000 and S = 01000000. A pair consists of the two
direct operands, S, then the two complementary operands. Each operand
at width zero is DU. To write an operand at positive width, first write
the operand for its remaining higher digits, then double each symbol.
If the shorter operand has even length, add UD at the end of the direct
version or at the beginning of the complementary version. For a set low
digit append U to a left operand or prepend D to a right operand.
Complement all digit values when writing the complementary half.

In the real tag program, DD and UU each leave one copy and UD leaves
nothing when read from phase 0. On a tie the extra symbols disappear
and S regenerates itself. An unequal digit advances S by four commands
relative to its unmarked phase, making the live 1 occur in phase 5.
Each complete tied pass therefore generates exactly the next plane
of tests. At width zero all remaining pairs repeat harmlessly while
the separate Thue–Morse body continues doubling.

## Tape probes and physical timing

Let L(h) = 4·2^h − 2. A width-h pair occupies 2L(h) + 2 groups for
positive h, or five at width zero. For place j less than h, set
c = 4·2^h − 2^j − 1. In the original tape interval [a,b) for a pair,
read bit a + 4c and the negation of bit b − 2 − 4c. The proof in
LoomRead identifies these probes exactly with digit j of each operand.
No source execution or operand-dependent calendar is used.

Install a Restart record for each eight-command group through the
tested planes. Empty lists need no data records. The two projected
digits feed the record at offset L(h−j) within each pair on plane j.
All other records tie. Initial tape length, record count and finite patch size
depend only on h and N. The actual payload
varies with the data. The patch has at most 100344 + 61606 times the
initial tape length in cells.

Each group takes 41069 Rule 30 ticks. Its commands begin at offsets
0, 4500, 9000, 13500, 18000, 22644, 24021 and 32545. The first detector
hit is exactly at the opening of a marked command or 1376 ticks later.
The functional simulation uses the existing history tag. The detector
reads only an ordinary bounded neighborhood in space and time.

## Dependence

LoomChange shows that a single changed digit alters only its own raw
record. LoomHot shows that every pair and digit can decide the first
genuine source mark, in either direction, with all other pairs equal.
LoomRegular rules out a finite-state input test, even on single pairs.

For two nonzero discrepancies at the same digit, let the first be
a late report. Reset only site −2 sixteen ticks before it. LoomRoute
proves that the next report now lands exactly at the other comparison,
preserving its original absolute time. LoomSecond proves that this
later command really is marked on the same source trajectory when
stepping beyond its first mark. For a single discrepancy the same
reset suppresses every future alarm. This diagnostic is separate
from the unmodified installation and autonomous evolution.

Run `python -m research compass_bell_crest_loom 2 2,0 --diagnostic`. The original
source first marks at command 317. The physical alarm appears at tick
1625711. The reset at tick 1625695 removes it. Independent replay checks
every detector tick through 2036589 and the actual reached packet rows.
Lean covers the entire infinite continuation.

The result concerns a structured language for a fixed source table.
The public list of possible tests remains finite. Compiling arbitrary
cyclic tag tables would require a further construction.
