# A generated selector changes the next Queue launch date

Read site 2 at every tick from time zero. Compare each new bit
with its value eleven ticks earlier. The first difference is a
missing high. With k cards it occurs at tick 314 + 30580k iff
the final selector is one. Otherwise the word 01111011111
repeats forever with least period eleven. No dates or inputs
are supplied to the observer.

Each card supplies an input bit b and a four-bit truth table g.
The previous physical output is a. The next one is bit 2a+b
of g, numbered from zero. Tables 6, 7, 8 and 14 give XOR,
NAND, AND and OR. Only the initial bit is supplied directly.

## The two launches

The same Fast.Queue reader is used everywhere. Its header is
0x24312, origin age 37, period 1, cut 17. A local comparison
of positions 1 through 17 determines a unique full tape at
each contact. The single appendant is empty.

At card i counting from zero, set T = 1668i and
J = 159 + 15637k − 1181i. The physical locations are

| Tick | Site | Contents |
|---|---|---|
| T | J | Previous result a |
| T + 1100 | J − 1063 | First head, encoded as the complement of a |
| T + 1100 + d | J − 1067 + d | Second head b |
| T + 1668 | J − 1181 | Next result |

The first launch parses ab and its unique raw wait is d,
three ticks on zero and one on one. The next launch parses b.
The two addresses in the moving Queue frame are 0 and 3.
After these contacts, 71 Field gates return the new selector.
A fresh two-symbol job starts on each card. We prove no empty
parse after the second launch or persistence of a single Queue
across cards.

## What changes under an edit

In a separate run complement either or both physical head sites
at their listed dates. The second head cell still reads b just
before its possible edit. Its timing uses the ordinary wait.
The next selector is exactly the same truth table applied to the
edited input bits. Every later card resumes with this new result.
The eleven-tick comparison keeps its original phase throughout.
An edit at the first head need not preserve a legal Queue parse.

For example, run

    python -m research compass_bell_crest_tempo_field_carry 010
    python -m research compass_bell_crest_tempo_field_carry 010 --edit 0 0 1

The ordinary OR run has selectors 011, second launches at 1103
and 2769, and a first missing high at 61474. Changing the first
card's second head gives selectors 000. The last launch now
moves to 2771, and the oscillator continues forever.

## Installation and scope

The patch starts at site 9 and contains 151 + 15637k bits.
The west has period 143 and the east is blank. The backward
preparation uses one of two constant 1100-bit strings for b
and an eleven-cell mask indexed by (g,b). It uses neither
intermediate results nor launch dates. One operand may affect
many initial sites. Changing the initial selector changes just one.

Import Rule30.CompassBellCrestTempoFieldCarryScan. In the
Flare.Carry namespace, Ready.reached gives the ordinary contacts.
Ready.replay and Ready.diagnostic handle all raw edits and the
full clock histories. Carry.all covers every finite binary tape
for a single empty appendant and marked phase zero. This last
interpretation just computes OR. The general gate list is a
one-bit computation of supplied finite length. Open-ended
renewal and arbitrary cyclic tag simulation remain open.
