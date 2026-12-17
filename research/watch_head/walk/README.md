# A 24-tick walk through every pair of natural numbers

At every handoff Rule 30 changes exactly one of two amounts by one.
It keeps the other amount and every unselected storage bit. On one
orbit, **every pair of amounts occurs infinitely often**, including
0,0. Both banks grow and shrink at arbitrarily late times. Every bit
of both banks is set and cleared infinitely often.

A record in the next higher slot is occupied and released. After
each of these two writes, its new bit selects a lower bank twice.
The two bank choices reverse after the release. Higher records survive
the entire sequence. At slot zero the selected writes occur in two
literal cells. Changing just one earlier write switches which one
receives a one.

All of this follows one fixed walk. A single increasing rank determines
the whole future. There is no freely programmable next instruction or
general halting test.

## Watch the same two records

```sh
make orbit_fast
python3 -m research watch_head_walk 0 --steps 12
python3 -m research watch_head_walk 3 --steps 8
python3 -m research watch_head_walk --flip 0
python3 -m unittest discover -s tests -p test_watch_head_walk.py
lake build Rule30.WatchHeadWalkPair
```

The argument is the initial rank. Bank X and bank Y each have a bit
at every address. Their amounts count the ones. Ray j here means
physical site j+t at tick t. The first example starts with both banks
empty. X₀ and Y₀ are the raw bits on rays −5 and −6 throughout.

| Tick | X,Y amounts | X₀,Y₀ | Next change |
| ---: | ---: | ---: | --- |
| 0 | 0,0 | 00 | Set Y₀ |
| 24 | 0,1 | 01 | Clear Y₀ |
| 48 | 0,0 | 00 | Set X₀ |
| 72 | 1,0 | 10 | Set X₁ |
| 96 | 2,0 | 10 | Clear X₀ |
| 120 | 1,0 | 00 | Set Y₀ |
| 144 | 1,1 | 01 | Clear Y₀ |
| 168 | 1,0 | 00 | Clear X₁ |
| 192 | 0,0 | 00 | Set Y₀ |
| 216 | 0,1 | 01 | Clear Y₀ |
| 240 | 0,0 | 00 | Set X₀ |
| 264 | 1,0 | 10 | Set Y₁ |

At ticks 0 and 48 both complete bitmaps agree. The selector on
ray −4 is one at tick 0 and zero at 48. This gives different
increments from the same amounts. The same comparison holds at
every pair of ranks 8h and 8h+2.

## Two physical dependencies

Start the second example at rank 3. Its first operation sets X₁.
At tick 2 a scan writes zero at site −2, ray −4. At tick 96
the next scan launches. It reads the zero at tick 98 and goes on to a
higher address. One block later the two raw records X₀ and Y₀
are still 00. The selector on ray −4 is one. The next block
gives 01.

In a diagnostic copy, reverse only the contact write at tick 2.
The return now stops at −4. At tick 120 both records are still
00, the selector is zero, and tick 144 gives 10. This changes
which bit is written. No decoded state is assumed for the edited
future. On the ordinary run X₁ is cleared at tick 120.

For a second dependency, return to the first example. At tick 24
the X₀ and Y₀ cells hold 01. By tick 72 ray −8 contains their NOR.
It selects the bank in slot one. Its zero causes no change on
ray −9 by tick 96. Changing only Y₀ at tick 24 makes the NOR one
and ray −9 toggles. The proof allows all four assignments at tick 24.
For any of them, complementing the NOR cell alone at tick 72 reverses
the change on ray −9. Both experiments recur every 32 blocks.

## What the local rule does

Let the six cells on rays −1 through −6 hold A, A, C, D, X₀, Y₀.
For every assignment of these five bits the following equations
hold over 24 ticks, given the ordinary source above them. Cells
farther down are arbitrary.

```text
A'  = NOT A
C'  = C XOR (NOT A)
D'  = D XOR NOT (A AND C)
X₀' = X₀ XOR (A AND NOT D)
Y₀' = Y₀ XOR (if A then D else C)
```

While A is high exactly one record changes. D selects it directly.
While A is low C selects either a Y₀ toggle or a hold of both.
The whole X₀,Y₀ register is present at every handoff.

## Higher slots

The source is one 11-cell word `10011101100` at sites 0 through 10,
followed by repetitions of `0000010111`. The left background is blank.
After every 24 ticks the entire right half returns translated
24 sites rightward. To install rank n, run the source 24(n+1)
ticks, then take the whole row in this translating frame.
The left edge is at −48(n+1). The two backgrounds are fixed for
all ranks. The leftmost one and the last mismatch with a ten-site
shift recover the rank from a bounded row window. Increase the
window by one cell on each side per tick.

At a handoff, launch the [carry scan](../contact/README.md)
from the source. Its first departure from 01 identifies address
i, the exponent of two in n+1. It selects slot k = floor(i/2).
Write B = 4^k. The storage ray for tap i is minus the distance
to the first one below the source at phase 2^i. The first distances
are 1, 3, 4, 7, 8 and 10. One phase is 24 ticks.

The local digit of slot k is floor(n/B) modulo eight. Its two
records are called primary and secondary. In even slots their
order is X,Y. In odd slots it is Y,X. For each k, let R(d) be the
raw bit at tap 2k+2 at phase dB. The mode is R(1) XOR R(3).

| Mode | Digit 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 00 | 10 | 00 | 10 | 10 | 11 | 01 | 00 |
| 1 | 00 | 01 | 00 | 10 | 10 | 00 | 01 | 00 |

The digit changes from 3 to 4 or from 7 to 0 at every lower
slot. Its two records then agree across the step. Higher digits
are untouched. Only the chosen slot has a one-bit change.

* For even i the raw bit at tap 2k+2 XOR R(3) selects the bank.
  Zero selects the primary record. A second raw cell at tap 2k+1
  distinguishes the two possible positions in the four-step cycle.
* For odd i the mode selects the bank. The raw bit at tap 2k+2
  gives the sign up to the fixed rule for this mode.

The observer uses a moving scan and fixed calibrations. It does
not set any cell or choose a duration. A remote scan can still be
under way at a subsequent handoff. The higher bits and amounts are
decoded. The physical selectors, contact signals and gate on the
first pair are separate local facts. No return signal to the
right-moving source is assumed.

## Repeated use of a written record

Fix a child k and any higher quotient h. At rank 4B(8h+1)−1,
the parent k+1 sets one of its two records. At rank 4B(8h+2)−1
it clears that very record. Let u be its freshly written value
on either occasion. It is also the physical reading at tap 2k+2.

* B blocks after either launch, the child chooses the secondary
  record exactly when u XOR mode is one.
* Three B blocks after the launch, the child adds one to the
  primary bank for u=0 or subtracts one from the secondary for u=1.

The new parent value lasts through both changes. Every bit above
the parent is preserved throughout both intervals. Positions k+3
and above can start with any finite pattern of primary bits.
The first contact writes zero. Its next visit after four B blocks
reads zero. The agreement is between endpoints. Reversing the
contact write reverses both child selectors after the second
parent launch. This last statement holds at every depth.

## Input and verification

`start(x,y,h)` gives an initial rank above h with exactly x and y
occupied bits. To place a primary bit, build base-four digits from
the high end. With current higher rank q, append digit 3 if the
desired bit equals the test “q is even”, or digit 0 otherwise.
Begin with 2·4^h, which represents all empty slots. The resulting
rank and input patch can be exponential in the amounts.

Import `Rule30.WatchHeadWalkPair`. The theorems are in
`Rule30.HeadWalk`.

* [Records](../../../Rule30/WatchHeadWalk.lean),
  [unit steps](../../../Rule30/WatchHeadWalkTurn.lean) and
  [input](../../../Rule30/WatchHeadWalkLoad.lean) give the arithmetic invariant.
* [Source](../../../Rule30/WatchHeadWalkSeed.lean),
  [Machine.select](../../../Rule30/WatchHeadWalkSelect.lean),
  [route](../../../Rule30/WatchHeadWalkRelay.lean),
  [payload](../../../Rule30/WatchHeadWalkGuard.lean) and
  [subsequent](../../../Rule30/WatchHeadWalkBridge.lean) give the infinite
  orbit, two dependent choices and the contact intervention.
* [Panel](../../../Rule30/WatchHeadWalkPanel.lean),
  [gate](../../../Rule30/WatchHeadWalkGate.lean),
  [nor](../../../Rule30/WatchHeadWalkRead.lean) and
  [exchange](../../../Rule30/WatchHeadWalkSwap.lean) verify the literal cells.
* [Machine.visits](../../../Rule30/WatchHeadWalkDecode.lean) and
  [Machine.actions, fork](../../../Rule30/WatchHeadWalkPair.lean) prove the
  recurrence and the distinct updates with the same two words.

The [replay](watch_head_walk.py) checks exact light cones.
AVX-512 runs covered 96 initial ranks, 51 contact interventions,
32 NOR checks and a 516-handoff orbit. The
[tests](../../../tests/python/watch_head/test_watch_head_walk.py) include all 32 independent
gate assignments and comparisons with Python. The general claims
use Lean proofs.
