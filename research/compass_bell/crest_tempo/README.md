# A computed result sets a recurring 39- or 52-tick pulse

[Five](../crest_five/README.md) can pass a Boolean result to
a recurrent NOR gate. On every renewal a single generated cell
determines when the next pulse will arrive. The same marker tests
five cells at **every ordinary tick after release**, on a line moving
six sites west per thirteen ticks.

The proof is in `Rule30.CompassBellCrestTempoRelease`, namespace
`Rule30.HiddenTile.Difference.Pivot.Tempo`. Use `reports` for the
unmodified orbit and `feedback` for the separate diagnostic. The
controller has seven recurrent states. This observation moves and
does not certify a stationary halt detector.

## Timing and state

Let k be the length of the Five formula program, before appending
four extra instructions 0001. The installation needs at most
33775 + 1696(k+4) cells between the same period-12238 west and blank
east for all formulas and assignments. At time 13(k+4), let t start
at zero. Read five cells starting at −⌊6t/13⌋−3, from west to east.
The word 01100 occurs exactly at multiples of 39 for false and exactly
at multiples of 52 for true, including t = 0. No result bit or list
of those dates goes into the installer.

At each multiple of thirteen, j = −6t/13. The ten cells starting at j
hold one of the following little-endian words.

| Value | Start | Signal | Coast | Wait | Return |
| --- | ---: | ---: | ---: | ---: | ---: |
| False | 636 | 671 | 958 | | 636 |
| True | 892 | 31 | 622 | 318 | 892 |

The western packet is 394239 at j−19. For **any** input pair at j
and j+1, the cell at j−6 thirteen ticks later is its NOR. The western
supply returns with the same displacement. These two statements need
no assumption on any cell at or east of j. Each arrow in the table
needs only its given ten-cell word and this supply. The ordinary-time
marker check uses 24 western cells and the ten-cell register.

The start words differ only at j+8. At any renewal in another copy,
flip just that site. From that point the same five-cell detector
reports at all multiples of the opposite period. The original orbit
requires no edits. The four extra instructions transform the two
possible formula results into register words c and a. Their first
three sites complete the same seven low cells of the start register.

## Replay

    python -m research compass_bell_crest_tempo 00000 --ticks 10000
    python -m research compass_bell_crest_tempo 00101 --ticks 10000 --switch 123
    python -m unittest discover -s tests -p test_compass_bell_crest_tempo.py

The first replay sees 257 pulses. The second starts with period 52
and switches after 6396 ticks from release. It sees 216 pulses.
The replay reconstructs the stock by left permutivity, checks every
program packet and all subsequent register words, and reads the
five-cell detector at each tick. The tests also exercise NAND on all
four inputs and both directions of the single-cell diagnostic.
