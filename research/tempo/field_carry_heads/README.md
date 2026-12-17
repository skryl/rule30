# Consecutive generated heads at both contacts

In this 32-phase cyclic tag program **the running selector is itself
a generated tape bit**. The tape seen by the third pass begins each
block with two consecutive heads. The ordinary Rule 30 row parses
the same pair at a [Carry](../field_carry/README.md) Queue job. The first
launch is followed by the second after one or three ticks, according
to the first generated head. Both source steps have local phase and
head readings on their actual launch dates.

The same field also runs the stationary site-2 clock. At a data
job, a single change to any one of four designated cells makes
the remaining jobs behave as in a fresh installation with this
input bit complemented. This reverses the clock verdict.

## Source

Let z(n) denote n zeros, H the word 1 z(31), and S(a) the word
000 a 1 z(27). The data bit b selects length L(b) equal to 16
on a one and 32 on a zero. Put P(b) = b (1−b) z(L(b)−2) and
B(a,b) = a b z(L(b)−2). The nonempty appendants are

| Phase | Appendant |
| --- | --- |
| 0, 1, 2 | B(0,1), B(0,0), S(0) H respectively |
| 3, 4 | P(0), P(1) |
| 5, 6 | 001 z(37), z(16) |
| 8, 9, 12 | HH, HH, S(0) |
| 16, 17, 18 | B(1,1), B(1,0), S(1) H |
| 24, 25 | H, H |

The mark is a one at phase 28. Start at phase zero. For m data bits
give one 32-bit word per bit with (1−b), b at offsets 3 and 4.
Then give one 32-bit word with a one at offset 5, then one 32-bit
word per bit with b at offset 6. All unspecified bits are zero.

1. The first pass writes the P blocks, the guide 001 z(37) and
   sixteen padding zeros for each one. Total written length is
   32m+40 regardless of the data.
2. The next pass reaches P(b) at phase 0 or 16 according to the
   parity a of its preceding bits. The occupied command writes
   B(a,b). The guide writes S(final parity) H.
3. The third pass starts at source step 96m+72 and phase 8.
   A block B(a,b) starts at phase 8+16a. A true first head
   appends H. A true second head appends HH or H according to
   phase. The terminal pair is at phases 11,12 or 27,28. An
   odd input marks on its last head. On even parity S(0)
   reproduces and the H count doubles each generation forever.

## Correspondence and changes

Only offset 4 of the original data words supplies the field. Use
d = floor(m/10) leading zero operands to reserve enough simulation
time, then the m data operands and the terminal probe, with the
same copy padding as [Phase](../field_carry_phase/README.md). For
n=m+d the card count N is n+floor(n/128)+1. The patch has
151+15637N cells. It contains no list of generated selectors,
source command dates or computed verdict.

For physical card i put j = 159+15637N−1181i. At tick 1668i+1100,
the adjacent cells at j−1101 and j−1100 give the terminal flag and
the generated selector. A second reading gets the flag at j−1103
and complements the raw Queue tap at j−1063 to get the same head.
One tick after a one, or three after a zero, the seven-cell reading
at j−1100 through j−1094 gives the next phase and next head.
The raw second tap is at j−1067 plus the wait.

Separate single changes use the flag at j−1103, the first raw tap,
the high endpoint of the second reading or the second raw tap.
Each of the four changes at any data card reverses the first head
and the physical wait of every later pair. At each subsequent job
boundary the whole western half-line through the selector agrees
with the independently installed complementary-input run. On a
positive run any of these single changes at the terminal pair
also suppresses the clock break permanently.

On a hit the period-11 word 01111011111 at site 2 first misses
a high at 314+30580N. The ordinary unedited spatial alarm 0011 at
−2 through 1 first fires one tick later. On a miss the clock
continues forever. The verdict for this language is odd parity,
with a length-only stationary deadline. The number of local pairs
is finite and unbounded over inputs. The first two passes and the
live growing suffix on misses use a single-valued global simulation.
Only the generated pairs through the probe have local launch
correspondence. The physical Queue jobs parse two-symbol tapes.
No full growing Queue tape or universal program is claimed.

## Proof and replay

Lean modules run from
`Rule30/CompassBellCrestTempoFieldCarryHeads.lean` to
`Rule30/CompassBellCrestTempoFieldCarryHeadsAlternate.lean`.
The main results in `Queue.Flare.Carry.Heads` are `written`,
`generatedHeads`, `dataRead`, `lastRead`, `every`, `alternate`,
`functional`, `grows`, `oscillator` and `repeater`.

```sh
python3 -m research compass_bell_crest_tempo_field_carry_heads 10
python3 -m research compass_bell_crest_tempo_field_carry_heads 10 --edit 0 --tap head
python3 -m unittest discover -s tests -p test_compass_bell_crest_tempo_field_carry_heads.py
```

The replay runs the literal tag table and checks the two launch
dates against both candidate rows. The source field in its output
always gives the original commands. The launches field gives the
measured trajectory, with the changed job reported before mutation.
For 10 the three consecutive source pairs start at steps 264, 280
and 315. Ordinary second launches at 1103, 2769 and 4437 lead to
a missing high at 92054. A first-tap change at tick 1100 and site
46007 moves the latter two second launches to 2771 and 4439.
No high is lost. Numerical clock checks end 22 ticks beyond the
deadline. Lean proves the infinite claims.
