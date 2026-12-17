# An arithmetic test writes the next credit bit

A Rule 30 packet runs an ordinary two-counter loop with four possible
control states. Each round a live cell chooses whether to pay an
extra unit into X. The resulting X changes which zero test succeeds.
The physical bit at that test selects the next state and hence the
next payment. One fixed 137-cell detector reports acceptance. It is
silent at every other tick, including the unbounded future on rejection.

For example, both rows below start with (X,Y)=(0,5). They differ only
at site 4,531. The initial states are 2 and 3. The arithmetic table,
timing markers and all unread commands are identical.

| Tick | Starting state 2 | Starting state 3 |
|---:|:---|:---|
| 0 | openY (0,5) | openY (0,5) |
| 780 | first (5,0) | first (6,0) |
| 1,170 | second (0,2), odd | first (0,3), even |
| 1,430 | openY (0,2), state 3 | openY (0,2), state 2 |
| 1,820 | first (3,0) | first (2,0) |
| 2,080 | odd at site 3,571 | even at site 3,571 |
| 2,600 | first (2,0) | first (1,0) |
| 2,730 | first (0,1), even | second (0,0), odd |
| 2,991 | sink | stop |
| 9,806 | silent | detector fires |

In a third run start in state 2 and invert **only site 3,571 at tick
2,080**. This takes the second path from the next round at tick
2,340 onwards and restores the alarm. Both ordinary inputs run
without intervention.

```sh
lake build Rule30.DoubleRelayDigit
python3 -m research double_relay_digit 5 --state 2
python3 -m research double_relay_digit 5 --state 3
python3 -m research double_relay_digit 5 --state 2 --edit 1
python3 -m research double_relay_digit 9 --state 0 --jumps 21130230 --accept 1001
python3 -m unittest discover -s tests -p test_double_relay_digit.py
```

## The class of programs

A state q=2g+c has a label bit g and credit c. The table gives two
destinations per q, ordered even then odd, and four independent
acceptance bits. [The source](../../../Rule30/DoubleRelayDigitProgram.lean)
uses only INC, DECJZ and HALT. Each step takes 1 to 390 ticks.
Starting at `openY` with (0,w), it does the following.

1. At w=0 enter `stop` or a nonhalting `sink` according to q.
2. For positive w transfer Y to X. The first unit pays 1+c, each
   remaining unit pays one. Now X=w+c and Y=0.
3. Decrement X in pairs, paying one Y per complete pair. An even X
   exhausts at `first` and an odd X at `second`. At that zero test
   Y=⌊(w+c)/2⌋. The value r=(w+c) mod 2 is a **literal Rule 30 cell**.
4. When c=1 and the zero occurred at `first`, remove the extra Y.
   Return to `openY` in the state T(q,r), with (0,⌊w/2⌋). This is
   the starting condition for the next round.

The default table copies r into the next credit and retains g.
An odd w can change both X and the Y quotient before the correction.
The normalized quotient after the correction always halves.
Consequently the incoming binary digits are fixed by the input.
The table acts as a finite automaton on those digits and this class
has a decidable halting problem.

## Physical state and clock

The [five-state device](../../two/five_maps/README.md) supplies four packets.

| q | Packed cells | Cell 6 | Cell 7 |
|---:|---:|---:|---:|
| 0 | 78 | 1 | 0 |
| 1 | 238 | 1 | 1 |
| 2 | 50 | 0 | 0 |
| 3 | 178 | 0 | 1 |

A slot is ten 13-tick commands moving the packet 60 cells left.
[The installer](../../../Rule30/DoubleRelayDigitTape.lean) uses w+1+⌊w/2⌋
identity slots for the transfer and bulk pairs, then three slots.
The first toggles c by the incoming low digit of w so cell 7 becomes
r. The second preserves the packet. The third looks up the table
using the two visible bits and the same incoming digit. Every possible
state is handled at each slot, independently of all earlier answers.

The transfer into X ends at 130(w+1) ticks. Write B=130(w+1+⌊w/2⌋).
If w is even and c=0, the actual zero test is at B. Otherwise it is
at B+130. At B+130 the answer is present for **all** cases, and at
B+390 the new credit is ready. `--edit` changes the site at B+130
in a selected zero-based round when g=1. At the intervention the
trace prints the pre-edit reading. The rerouted instruction guarantee
starts 260 ticks later.

A final slot maps the acceptance bit to the terminal receiver.
For L slots including this one, let N=10L+106. The shortest tested
padding is d=8⌈7N/48⌉. If its strip check fails the encoder uses
d=2048N. With M=N+d the patch begins at −66M, has length 120M+73+w
and has alternating left and blank right tails. The initial packet
begins at 6M. The three high markers are at 6M+8, 18M+24 and
54M+72+w. The fixed detector at sites −64 through 72 can fire only
at tick 13M+4. There are at most 7w+1 slots, so the patch length
and maximum reporting delay have linear bounds.

## What is proved

* [realizes and oneSite](../../../Rule30/DoubleRelayDigitInput.lean) prove
  the finite encoding and exact one-cell initial difference for
  states 2 and 3. [View.step](../../../Rule30/DoubleRelayDigitView.lean)
  bounds the instruction latency, including the terminal path.
* [exact](../../../Rule30/DoubleRelayDigitIndex.lean) recovers each instruction,
  state and both amounts through the decision from one current row.
  The reader takes a window including the rightmost marker. It
  recovers the timing and magnitude and uses the fixed transfer
  schedule. [The local read](../../../Rule30/DoubleRelayDigitRead.lean)
  uses two adjacent cells and at most 129 ticks of forward evolution.
  It needs no previous reading, external clock or table.
* [round](../../../Rule30/DoubleRelayDigitRound.lean) identifies the actual
  zero-test site and the new valid configuration. [update, pulse
  and classification](../../../Rule30/DoubleRelayDigitResult.lean) give the
  table recurrence, exact all-time alarm and halting criterion.
* [redirected](../../../Rule30/DoubleRelayDigitEdit.lean) proves the rerouted
  continuation at the same physical date. [Dual.later, Dual.amounts,
  Dual.sameDate and reverse](../../../Rule30/DoubleRelayDigit.lean) propagate
  the opposite credits, X values, physical tests and detector
  results through any remaining positive quotient for the default
  table.

The tests compare every decoded checkpoint of 48 unedited runs
against an independent instruction interpreter. They also check the
raw empty-test sites, the two initial cells' alternatives, all eight
source exits to all four destinations and late intervention suffixes.
