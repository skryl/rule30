# Physical feedback in two-counter Rule 30 programs

## A single input cell controls how often a shared test runs

[RelayBypass](../../../Rule30/DoubleRelayBypass.lean) runs a fixed two-counter
program on the command sequence described below. It changes both the
amount transferred and the next instruction after exact division on
Y. One input bit can skip arbitrarily many visits to a shared
`DECJZ X`, then return to that instruction with a different operand.
The bit also determines whether a fixed detector ever fires.

For example, these two finite initial patches differ **only at site
16,272**. Both start at the same instruction. Neither run uses any
later edits.

| Tick | Bit 0 | Bit 1 |
|---:|:---|:---|
| 0 | branch (12,0) | branch (0,18) |
| 1 | takeX (11,0) | other (0,18) |
| 6,236 | collectX (6,0) | single (0,3) |
| 6,240 | branch (6,0) | no instruction |
| 10,400 | branch (0,3) | branch (2,0) |
| 12,484 | sink (0,0) | stop (0,0) |
| 35,100 | silent | detector fires |

```sh
python3 -m research double_relay 6 --seed 0
python3 -m research double_relay 6 --seed 1
python3 -m research double_relay 8 --bypass 2
python3 -m research double_relay 8 --bypass 2 --flip-branch
lake build Rule30.DoubleRelayBypassImmediate
python3 -m unittest discover -s tests -p test_double_relay.py -k bypass
```

### Which instruction runs

The [program](../../../Rule30/DoubleRelayBypassProgram.lean) compares arbitrary
unary inputs x and y, then converts the difference D=|x−y| into
groups. If x<y the first shared test sees (2D,0). If x>y it sees
(0,3D). Equal inputs finish without entering this loop. X groups have
two units each. Fresh Y groups have three units each. A round pairs
groups and produces one group on the opposite side for every pair.

* An odd leftover group is discarded. A positive quotient stays on
  the opposite side and goes through the shared test.
* After an exact division on X, each Y triple is converted back to
  two X units, then the program returns to the shared test.
* After an exact division on Y, each X pair pays only **one** Y unit.
  The next instruction is `single`, a direct Y test. This loop keeps
  using single Y units until an odd remainder or termination.

At one group, X ends in `stop` and Y in a nonhalting `sink`.
[View.step and correct](../../../Rule30/DoubleRelayBypassView.lean) prove the
instruction simulation with a bound of 1,040 Rule 30 ticks per step.
[The reader](../../../Rule30/DoubleRelayBypassRead.lean) recovers the instruction
and both amounts from one row, including all intervening checkpoints.
It reads the timing markers, counts the rails and uses a short
instruction table. The rail lengths recover D. At a round of w groups
the [mode](../../../Rule30/DoubleRelayBypassMode.lean) is true exactly when
the preceding round had 2w groups. The live side bit then decides
whether the Y loop is active. At the start of a round the two physical
side wires need no parity correction. The reader can use finite forward
cones from the row and needs a window wide enough to include the markers.

### Two uses of the selector

In `--bypass`, the optional `--flip-branch` reverses site c+72 at
the first shared test. The data at c+74 and the instruction being
tested stay fixed. [comparison](../../../Rule30/DoubleRelayBypassRoute.lean)
proves this separation. The intervention changes the execution from
the following tick onward. It is a causal experiment.

In `--seed`, the encoder prepares a common row by running the (0,D)
installation with X first up to that test, A=1,040D+4 ticks. It
sets the initial input at c+72 to e. For the installation width
parameter M, the patch starts at −66M−A, has length 84M+139+2A
and places the input at 6M−480D+72. The left exterior alternates
and the right exterior is blank. [Seed.oneSite and Seed.realizes](../../../Rule30/DoubleRelayBypassInput.lean) prove the exact single-cell
difference and the halting equivalence for both choices. Here e
defines the **initial operands**, (2D,0) or (0,3D). Site c+74 is
still zero for both choices. During the opening pass the
[seed reader](../../../Rule30/DoubleRelayBypassImmediate.lean) uses c+72 at
time zero and the next complete packet for the remaining instructions.
[Seed.Full.step](../../../Rule30/DoubleRelayBypassSeed.lean) covers the first
1,036 ticks and the handoff to the ordinary simulation. Seed.exact
covers every tick through the decision at 2,080D+4. Seed.pulse proves
that the fixed detector fires exactly at time 13M−1,040D if e=P(D),
where P is the XOR of all binary digits below the leading one.
Otherwise it never fires.

### Exact visit count

Choose any k>0 and a≥0, and set D=(2k+1)·2ᵃ. Measure times from
the first shared test. Write T(w)=2,080(D−w). At each of the a
intermediate values w=(2k+1)·2ⁱ for i=a−1 down to 0, the two paths
reach `collectX (2w,0)` and `single (0,w)` at T(w)−4. At T(w)
only the first executes `branch`. Both side wires at these times
equal e. At T(k) both paths return to `branch`, with (0,3k) and
(2k,0) respectively, and both wires equal 1−e.

[split and rejoin](../../../Rule30/DoubleRelayBypass.lean) give those physical
sites and operands. [count](../../../Rule30/DoubleRelayBypassSchedule.lean)
and [Seed.count](../../../Rule30/DoubleRelayBypassImmediate.lean) prove that
the sorted list is exhaustive across **all** ticks in (0,T(k)].
There are a+1 visits for bit 0 and one for bit 1. The magnitude still
decreases every round. This fixed program has a decidable outcome
and does not yet simulate an arbitrary two-counter program.

### A sequence of independent choices

The same program accepts an arbitrary binary word and a separate
one-cell input e. Start with any positive tail k. Read the word
backwards and replace the current magnitude u by 8u+5+b for each
symbol b. In the actual orbit the symbols appear in forward order.
Three halvings consume one symbol and restore the original side e at
the common test with u groups.

At the first interior half both physical wires say whether b=e.
Even if the symbol changes, the equality bit arrives **2,080(4u+3)
ticks later and 960(4u+3) sites to the left** of the block's initial
test. The other two wire values are 1−e and e. A match skips exactly
one shared instruction in the block. The following table gives the
decoded instruction at each candidate test time, with a dash for
the absence of a checkpoint at that tick.

| e | b | First interior half | Second interior half | Return |
|---:|---:|:---|:---|:---|
| 0 | 0 | branch (0,3(4u+2)) | — | branch (2u,0) |
| 0 | 1 | branch (2(4u+3),0) | branch (0,3(2u+1)) | branch (2u,0) |
| 1 | 0 | branch (2(4u+2),0) | branch (2(2u+1),0) | branch (0,3u) |
| 1 | 1 | — | branch (2(2u+1),0) | branch (0,3u) |

[Code.letter](../../../Rule30/DoubleRelayBypassCodeRun.lean) proves all three
rounds at every split of the word. [Code.wire and Code.count](../../../Rule30/DoubleRelayBypassCodeList.lean) give the relative wire
coordinates and an exhaustive sorted list of all shared test visits.
Including the initial test and the final return to k, there are
**1+2n+count(1−e)** visits for n symbols. Changing only e selects
the complementary subset of blocks. The detector depends on e=P(k)
after all blocks. It does not report the number of matches.

```sh
python3 -m research double_relay 1 --seed 0 --symbols 0
python3 -m research double_relay 1 --seed 1 --symbols 0
python3 -m research double_relay 1 --seed 1 --symbols 1
lake build Rule30.DoubleRelayBypassCodeList
```

The commands sample both wires at every half and print the predicted
test times. For k=1 the two symbols use D=13 and D=14. Try
`python3 -m research double_relay 13 --seed 0` to replay every instruction
and the stationary detector for the first example.
[Code.bounds](../../../Rule30/DoubleRelayBypassCode.lean) gives
k·8ⁿ ≤ D < (k+1)·8ⁿ, so direct physical replay becomes expensive
quickly. The word is encoded in the initial magnitude and the allowed
control flow remains the fixed division program.

## One fixed command tape, many starting points

[RelayRuler](../../../Rule30/DoubleRelayRuler.lean) runs the binary division
program below with a single fixed sequence of command pairs. The
inputs determine how much of the sequence to use. Every even remaining
height is a legal place to start reading the same two-counter program,
including heights the original execution skips. Each start uses the
row already present in the uninterrupted Rule 30 orbit.

For example, with x=0 and y=8 the original shared X-zero tests read
0000. The same run also contains all seven nonempty words of length
up to three ending in zero. Starting at seven groups gives 010,
starting at six gives 110, and both visits share the final zero.

| Start in groups | First shared test tick | Selector site | X-zero word |
|---:|---:|---:|:---|
| 8 | 8,324 | 21,648 | 0000 |
| 7 | 10,404 | 20,688 | 010 |
| 6 | 12,484 | 19,728 | 110 |
| 5 | 14,564 | 18,768 | 100 |
| 4 | 16,644 | 17,808 | 000 |
| 3 | 18,724 | 16,848 | 10 |
| 2 | 20,804 | 15,888 | 00 |
| 1 | 22,884 | 14,928 | 0 |

```sh
python3 -m research double_relay 0 --ruler 8 --library
python3 -m research double_relay 0 --ruler 8 --restart 7
python3 -m research double_relay 0 --ruler 8 --restart 7 --controls 8
lake build Rule30.DoubleRelayRuler
python3 -m unittest discover -s tests -p test_double_relay.py -k ruler
```

The first command samples the two literal wires together in one run.
The second decodes the full program suffix at seven groups.
It visits branch (14,0), branch (0,9), branch (2,0), then stop.
The third flips only site 21,648 at tick 8,324. This overrides the
selector on pass 8 before the seven-group start. The later tests now
visit branch (0,21), branch (6,0), branch (0,3), then sink.
The stationary detector goes from a single hit at tick 55,072 to silence.

### What the encoder and observer do

For D=|x−y|>0, the two command slots in each pass hold one of
four pairs of two-bit opcodes.

| Number of passes | First opcode | Second opcode |
|---:|:---|:---|
| min(x,y) | 10 | 01 |
| 1 | 11 if x>y, otherwise 00 | 01 |
| D−1 | 10 | 10 |
| 2D | 10 | 01 when marked, otherwise 10 |

When D=0 only the first line occurs. In the last segment count
remaining passes h down from 2D to one. Mark h=2k−1 when k>1 has
an even number of trailing binary zeroes. The first marks are at
heights 5, 7, 9, 13, 17. Each mark omits one physical inversion.
[RelayRuler.layout and nesting](../../../Rule30/DoubleRelayRulerTape.lean)
prove the table and the common suffix property. The same set of
marks works at every width. This statement concerns the commands.
The finite preimage compiler still constructs the actual Rule 30 row.

Write P(w) for the XOR of the binary digits below the leading one,
with P(0)=0. [RelayRuler.train](../../../Rule30/DoubleRelayRulerMask.lean)
proves that the mark at height h is
`P(ceil(h/2)) XOR P(floor(h/2))`. The live selector accumulates
these marks. At height h its value is the final side XOR P(ceil(h/2)).
For a program round with w groups the internal instruction observer
corrects this by XOR with `P(w) XOR P(ceil(h/2))`. The correction
vanishes at **every** shared branch, where h=2w. The two sites
c+72 and c+74 report the actual X-zero bit directly.

* [RelayRuler.correct and pulse](../../../Rule30/DoubleRelayRulerView.lean)
  prove instruction simulation and the exact stationary detector on
  the fixed tape. [RelayRuler.agreement](../../../Rule30/DoubleRelayRulerPath.lean)
  proves identical decoded instructions, amounts and times to RelayBits
  through the terminal decision. The padding lengths can differ.
  The detector still has no eventual period on the unary family (0,n).
* [RelayRuler.Stream.ready](../../../Rule30/DoubleRelayRulerStream.lean) puts
  the entire row at height 2w in the program entry relation. A restart
  at w uses the same number as the reference for all later decoding.
  [RelayRuler.shifted](../../../Rule30/DoubleRelayRulerChart.lean) reads the
  current row with this number and a bound on the right edge.
* [RelayRuler.suffix](../../../Rule30/DoubleRelayRulerRestart.lean) equates
  every decoded tick from that entry onward to a fresh ordinary run
  beginning its first division. [RelayRuler.library](../../../Rule30/DoubleRelayRulerRestart.lean)
  proves that (0,2^(n+1)) admits every word through length n+1 ending
  in zero. Swapping inputs gives every such word ending in one.
  These interpretations overlap. They all have the same final side
  and share one stationary detector.
* [RelayRuler.decisive](../../../Rule30/DoubleRelayRuler.lean) proves that a
  single selector flip at any restart preserves that decoded branch
  and complements all smaller restart outcomes, even off the original
  halving sequence. The alternate orbit has the opposite detector
  outcome. The choice to intervene is an external experiment.

## Every finite string at one X-zero instruction

[RelayBits](../../../Rule30/DoubleRelayBits.lean) is one fixed two-counter
program. In one uninterrupted Rule 30 orbit its shared DECJZ X
instruction can see **any prescribed nonempty binary string**, in order,
with no extra visits before the final stop or sink. A one means X is zero.
The two input counters determine the string. Both the occupied side
and the selector are literal Rule 30 bits at every visit.

For example, the counters (0,5) give 011. Changing **only site 13,584
at tick 5,204** preserves the decoded branch (10,0) and reverses both
subsequent tests. This also changes whether the fixed detector ever
fires. A second reversal on pass 11 restores the last result.

| Tick | Ordinary trajectory | Pass 5 reversed | Passes 5 and 11 reversed |
|---:|:---|:---|:---|
| 5,204 | branch (10,0) | branch (10,0) | branch (10,0) |
| 6,240 | pairX (8,0) | pairY (0,12) | pairY (0,12) |
| 11,444 | branch (0,6) | branch (4,0) | branch (4,0) |
| 13,524 | branch (0,3) | branch (2,0) | branch (0,3) |
| 15,608 | sink (0,0) | stop (0,0) | sink (0,0) |
| 34,480 | no hit at any tick | detector hit | no hit at any tick |

```sh
python3 -m research double_relay 0 --trace 011
python3 -m research double_relay 0 --bits 5 --controls 5
python3 -m research double_relay 0 --bits 5 --controls 5 11
lake build Rule30.DoubleRelayBits
python3 -m unittest discover -s tests -p test_double_relay.py -k bits
```

With `--trace` the positional argument gives the minimum of the two
counters. With `--bits` the two numbers give x and y directly. Either
initial instruction is allowed. Use `--y-first` to start on Y.

### Input, computation and physical clock

The [program](../../../Rule30/DoubleRelayBitsProgram.lean) removes matching
units and collects the excess into the initially smaller side, paying
pairs into X or triples into Y. For D=|x−y|>0, each visit has either
(2w,0) or (0,3w). The successive values of w are D and its nonempty
binary prefixes in decreasing order. At each round the program
transfers one group to the opposite register for each two consumed.
An exact division returns the quotient to the original side. A single
leftover group leaves the quotient on the opposite side. The last
singleton gives stop from X and sink from Y. Equal inputs skip these
rounds and stop precisely when the initial Y-first bit equals x mod 2.

To prescribe a string, start D at one. Read the adjacent pairs of
requested bits in reverse chronological order. Append a binary one to
D for a change, zero otherwise. Choose x>y for an initial one and x<y
for an initial zero. Any common offset is allowed. For length n+1
the construction uses 2^n ≤ D < 2^(n+1).

* [RelayBits.prescribed](../../../Rule30/DoubleRelayBitsTrace.lean) proves
  every requested visit and the exact fixed detector outcome.
  [RelayBits.exhaustive](../../../Rule30/DoubleRelayBitsLanguage.lean) excludes
  any other shared branch during the computation. Lean indexes the
  requested bits from the end, so s n is first and s 0 last.
* [RelayBits.marker](../../../Rule30/DoubleRelayBitsTrace.lean) identifies the
  entire set of omitted inversions on the transfer tape. They occur
  at remaining heights h that are odd binary prefixes of D above one.
  The compiler adds 2D to the larger unary height. There are
  N=max(x,y)+2D passes, linear in the unary input size.
* [RelayBits.repeated](../../../Rule30/DoubleRelayBitsLive.lean) identifies the
  branch at pass k=N−2w, tick 1040k+4. At c=6M−480k, sites c+72 and
  c+74 both give the X-zero bit. The marked width M is normally
  176(x+y+2D)+12. The same fallback compiler as Ferry applies.
* [RelayBits.exact](../../../Rule30/DoubleRelayBitsPath.lean) gives every
  ordinary configuration through tick 1040N+8. The
  [observer](../../../Rule30/DoubleRelayBitsRead.lean) reads one current row,
  decodes a pass from its two unary rails and packet, then uses at
  most ten local instructions to label internal checkpoints.
  [RelayBits.correct](../../../Rule30/DoubleRelayBitsView.lean) proves at most
  1,040 Rule 30 ticks per simulated instruction.
* [RelayBits.decisive](../../../Rule30/DoubleRelayBits.lean) proves that
  complementing c+72 preserves c+74 and the current configuration,
  then complements both wires at every later shared test and reverses
  the eventual detector outcome. [Live.respond](../../../Rule30/DoubleRelayBitsWire.lean)
  recovers a legal continuation at the next launch, 1,036 ticks after
  each edit. Each external edit deliberately overrides the ordinary
  transition at that test.
* [RelayBits.pulse](../../../Rule30/DoubleRelayBitsPhase.lean) fixes the only
  possible detector time at 13M+4. For unequal inputs it fires exactly
  when the final shared test reports zero for the X-zero bit.
  On (0,n), n>0, this means the binary digits below the leading one
  have even parity. [RelayBits.separates](../../../Rule30/DoubleRelayBitsLanguage.lean)
  proves no eventual period in n for either initial instruction.

The construction encodes the digits of the difference in the initial
tape. The physical selector accumulates their XOR with the initial
occupied side. Thus the finite branch language is complete even though
the two-counter program is fixed and its halting problem is decidable.
The result leaves open simulation of arbitrary two-counter programs.

## A payment changes the totals at every later shared test

[RelayRate](../../../Rule30/DoubleRelayRate.lean) transfers **pairs in X and
triples in Y**. One fixed two-counter program accepts arbitrary
independent initial amounts x,y and either starting instruction.
In a single unedited orbit it visits the same DECJZ X instruction
D=|x−y| times. The register totals can increase between visits.

At each visit the amount is either `(2w,0)` or `(0,3w)`, with w
descending from D to one. The program discards the first pair or
triple, then transfers the remaining groups at the opposite rate.
The next visit receives `(0,3(w−1))` or `(2(w−1),0)`. Transferring
pairs to triples increases the total whenever w>3. Each individual
increment and decrement is a separate ordinary instruction.

For x=0 and y=4, the first shared test sees eight units in X.
The next sees nine in Y. In a second run, setting **only site
11,808 to zero at tick 6,764** changes the INC instruction with
the same two nonzero amounts (2,3). Every subsequent visit to
DECJZ X now receives a different total.

| Tick | Ordinary | One selector changed |
|---:|:---|:---|
| 4,164 | branch (8,0) | branch (8,0) |
| 6,764 | addX (2,3) | addY (2,3) |
| 6,765 | add2X (2,4) | add2Y (3,3) |
| 6,766 | add3 (2,5) | |
| 7,280 | pullX (2,6) | pullY (4,3) |
| 8,324 | branch (0,9) | branch (6,0) |
| 11,444 | branch (4,0) | branch (0,6) |
| 13,524 | branch (0,3) | branch (2,0) |
| 14,568 | sink (0,0) | stop (0,0) |
| 32,192 | no hit at any tick | detector hit |

In the transfer labels the suffix denotes the donor. Thus addX
increments Y, and addY increments X. The blank entry is an
intermediate tick. The third command below assigns the next
selector independently, changing the last test back to branch (0,3).

```sh
python3 -m research double_relay 0 --rate 4
python3 -m research double_relay 0 --rate 4 --set 6 0
python3 -m research double_relay 0 --rate 4 --set 6 0 --set 12 1
lake build Rule30.DoubleRelayRate
python3 -m unittest discover -s tests -p test_double_relay.py
```

### Clock and instruction proof

The [source table](../../../Rule30/DoubleRelayRateProgram.lean) begins with
the Ferry comparison below. Each unmatched unit adds a pair or
triple to the empty side, X if x<y or Y if x>y. The [encoder](../../../Rule30/DoubleRelayRateView.lean)
uses two unary heights. It adds the triangular number `B(D)=D(D+1)/2`
to the larger input. There are `N=max(x,y)+B(D)` passes in all.
The second opcode omits an inversion precisely at remaining heights
`B(w)+1` for `1≤w<D` on the transfer tape. These marks depend only
on the number of groups. They stay unchanged under all interventions.

* [RelayRate.repeated](../../../Rule30/DoubleRelayRate.lean) gives every common
  instruction at tick `1040(N−B(w))+4`. Sites c+72 and c+74 report
  whether X is zero, where c is the center of the current pass.
  The physical X-zero bit is `(y<x) XOR odd(D−w)`.
* [RelayRate.exact](../../../Rule30/DoubleRelayRatePath.lean) identifies every
  label and both amounts at all ticks through `1040N+8`. The observer
  reads one marked current row. It recovers the group count from the
  largest triangular number below or equal to the remaining height.
* [RelayRate.correct](../../../Rule30/DoubleRelayRateView.lean) proves the
  ordinary simulation with at most 1,040 ticks per instruction.
  [RelayRate.pulse](../../../Rule30/DoubleRelayRatePhase.lean) gives the same
  fixed all-time detector as RelayAlt below. The only possible hit
  on sites −64 through 72 is at tick `13M+4`. For unequal inputs
  the condition is `(y<x)=odd(D−1)`. For equal inputs the starting
  direction must equal x modulo two.

### Independent selector assignments

For every q with `2q+2≤D`, the payment in pass
`k=N−B(2q+1)−q−1` reaches amounts `(2q,3q)`.
`rate_pass(x,y,q)` returns k. At tick `1040k+524`, site
`6M−480k−168` alone selects the instruction. Setting it to zero
selects addY and a next shared test with `(2(2q+1),0)`. Setting
it to one selects addX and a test with `(0,3(2q+1))`.
[RelayRate.decisive](../../../Rule30/DoubleRelayRateSelect.lean) proves the
effect on every remaining shared test and the fixed detector.
[Live.choose](../../../Rule30/DoubleRelayRateSwitch.lean) proves that the
new direction and the entire remaining tape are valid together
516 ticks later.

`RelayRate.independent` allows one assignment per even round. Each
bit sets the following odd round, and the next even round transfers
at the opposite rate before another assignment can occur. The last
bit selects the alarm. These assignments test causality. The ordinary
program runs autonomously without them. It has a descending group
count and one prescribed rule for the next instruction, so the
increase in register totals does not give arbitrary multiplication
or unbounded growth on a single input.

## The same physical DECJZ X alternates between both outcomes

[RelayAlt](../../../Rule30/DoubleRelayAlt.lean) reaches **both outcomes of
one shared instruction on the same autonomous orbit**. On inputs x
and y, the two-counter program comes back to DECJZ X exactly
D=|x−y| times. It copies or doubles D, D−1, …, 1, alternating the
choice on every visit. The branch bit is a physical cell. The
stationary detector still uses sites −64 through 72.

For X=0 and Y=3, the ordinary run copies three, doubles two and
copies one. A separate diagnostic run reverses only site 20,880 at
tick 3,124. The test still reads the same two amounts at that tick.
The changed output reverses all three arithmetic choices.

| Tick | Ordinary run | First test output reversed |
|---:|:---|:---|
| 3,124 | branch (3,0) | branch (3,0) |
| 6,244 | reliefX (0,3) | reliefY (6,0) |
| 13,524 | branch (0,2) | branch (2,0) |
| 15,604 | reliefY (4,0) | reliefX (0,2) |
| 19,764 | branch (1,0) | branch (0,1) |
| 20,804 | reliefX (0,1) | reliefY (2,0) |
| 21,848 | stop (0,0) | sink (0,0) |
| 48,208 | detector hit | no hit at any tick |

```sh
python3 -m research double_relay 0 --alternate 3
python3 -m research double_relay 0 --alternate 3 --controls 3
python3 -m research double_relay 0 --alternate 4 --controls 14
lake build Rule30.DoubleRelayAlt
```

The [program](../../../Rule30/DoubleRelayAltProgram.lean) changes one zero
exit in Loop below. After the return debits bring the amount down
to w−1, transfer that amount just once. Each DEC and INC in this
transfer now gets a separate launch. At the end the opposite register
is occupied. The cross test jumps directly to the same DECJZ X.
The number of physical passes stays `N=max(x,y)+2D²`.

[RelayTrack](../../../Rule30/DoubleRelayAltGate.lean) allows an independent
choice of the second opcode in each pair while preserving the two
unary rails. For RelayAlt it changes from 10 to 01 when the remaining
physical height equals `2w²+1` for `1≤w<D`.
[RelayAlt.marker](../../../Rule30/DoubleRelayAlt.lean) proves this arithmetic
formula. These positions depend only on the magnitude of the input
difference. The direction in the packet determines which amount is
doubled. Reversing the selector does not require replacing any of
the marked opcodes.

At amount w the shared test is at `1040(N−2w²)+4` and its center is
`c=6M−480(N−2w²)`. Here M is the width parameter recovered from the
row. Sites c+72 and c+74 both read `(y<x) XOR odd(D−w)`.
`RelayAlt.repeated` and `RelayAlt.alternates` prove this for every
w from D down to one. [RelayAlt.exact](../../../Rule30/DoubleRelayAltPath.lean)
gives the decoder at every tick through the decision.
[RelayAlt.correct](../../../Rule30/DoubleRelayAltView.lean) proves the ordinary
simulation. [RelayAlt.pulse and classification](../../../Rule30/DoubleRelayAltPhase.lean)
give the all-time detector and the halt condition. For unequal inputs
the only hit is at `13M+4` when `(y<x)=odd(D−1)`. For equal inputs
the original direction must equal x modulo two.

Two interventions separate the physical effects.

* [RelayAlt.decisive](../../../Rule30/DoubleRelayAlt.lean) reverses c+72 alone
  at a shared test. This deliberately forces an outcome inconsistent
  with the current X. Site c+74 and the decoded label and amounts
  stay fixed. After 1,036 ticks the packet is valid for the other
  arithmetic path. At 1,040w ticks the return debits receive the
  opposite total, w or 2w. Every later test and the detector outcome
  change. [Live.respond](../../../Rule30/DoubleRelayAltWire.lean) works after
  earlier changes too.
* `RelayAlt.balanced` changes a selector before an INC with equal
  register amounts q, for any `2q+2≤D`. Both continuations from
  the INC are legal ordinary source runs. With x=0, y=4 and q=1 the
  selector is site 31,440 at tick 14,564, in pass 14. Tick 15,600
  reads giveX (1,1) or giveY (1,1). Tick 16,640 reads crossX (1,2)
  or crossY (2,1). The final three tests and the detector reverse.
  `alt_pass(x,y,q)` computes this pass.

These are fixed programs with closed-form round lengths. The live
direction survives through real counter operations, but the
alternation rule does not express arbitrary program flow.

## An unbounded number of visits to one DECJZ X

[Loop](../../../Rule30/DoubleRelayLoop.lean) is a fixed ordinary two-counter
program on arbitrary initial X=x and Y=y. Set D=|x−y|. One uninterrupted
Rule 30 orbit visits the **same DECJZ X instruction D times**, with
the occupied register holding D, D−1, …, 1. At each visit the actual
X-zero output chooses between copying to Y and doubling into X. The
new amount then supplies the debits of the return sweep. All amounts
are natural numbers.

For x=0 and y=4, changing just site 31,680 at tick 14,044 redirects
**all three remaining tests**. Both registers contain one at the
change. Here and below changes are applied after the indicated
Rule 30 update and before the next one.

| Tick | Unedited | One reversed increment |
|---:|:---|:---|
| 4,164 | branch (4,0) | branch (4,0) |
| 14,044 | giveX (1,1) | giveY (1,1) |
| 14,560 | crossX (1,2) | crossY (2,1) |
| 18,724 | branch (3,0) | branch (0,3) |
| 21,844 | reliefX (0,3) | reliefY (6,0) |
| 29,124 | branch (2,0) | branch (0,2) |
| 31,204 | reliefX (0,2) | reliefY (4,0) |
| 35,364 | branch (1,0) | branch (0,1) |
| 36,404 | reliefX (0,1) | reliefY (2,0) |
| 37,448 | stop (0,0) | sink (0,0) |
| 82,528 | detector hit | no hit at any tick |

The third command below also reverses the return increment at pass
16, then another increment at pass 32. The shared tests see X equal
to 4, 3, 2 and 0 in that run.

```sh
python3 -m research double_relay 0 --loop 4
python3 -m research double_relay 0 --loop 4 --controls 13
python3 -m research double_relay 0 --loop 4 --controls 13 16 32
lake build Rule30.DoubleRelayLoop
python3 -m unittest discover -s tests -p test_double_relay.py
```

### Ordinary program and clock

The [instruction table](../../../Rule30/DoubleRelayLoopProgram.lean) uses only
INC, DECJZ and HALT, with a separate nonhalting sink. It starts with
the comparison described under Ferry. Once one side empties, the
remaining units go into that side. Call it S and the other register T.
The packet bit g selects S, with false for X and true for Y. Suffixes
X and Y on labels denote S. For example, giveX increments Y.

For each w from D down to one the program performs these operations.

1. Test X at the shared label. With X nonempty, copy w units from X
   to Y. With X empty, double w units from Y into X.
2. Take one unit from T per copy or two per doubling. Skip the first
   reimbursement and deposit each subsequent unit into S. The result
   in S is w−1. At zero exit to stop for g=false and sink for g=true.
3. Transfer w−1 units from S to T and then back to S. Return to the
   shared label. A pair of physical inversions retains g through each
   arithmetic pass.

The [encoder](../../../Rule30/DoubleRelayLoopView.lean) calls Ferry with unary
heights `x+2 max(x−y,0)²` and `y+2 max(y−x,0)²`. It supplies no list
of source configurations or test results. Each round uses
`w+w+(w−1)+(w−1)=4w−2` passes. The total is `N=max(x,y)+2D²`,
including the initial comparison and collection. Each pass takes
1,040 ticks. The common test for w occurs at `1040(N−2w²)+4`. If c
is the launch center of that pass, sites c+72 and c+74 both equal
the X-zero bit. [Loop.repeated](../../../Rule30/DoubleRelayLoopPath.lean)
proves this at all D occurrences.

[Loop.exact](../../../Rule30/DoubleRelayLoopPath.lean) gives the label and
both amounts, or no instruction, at every tick through `1040N+8`.
The observer uses one current row with any bound covering its right
edge. It recovers time and width M from the two fronts and reads the
remaining rails by finite cones. For a post-comparison height h,
`floor(sqrt(h/2))` and the offset above that square recover the
[stage](../../../Rule30/DoubleRelayLoopClock.lean). The packet supplies the
direction. [Loop.correct and Loop.pulse](../../../Rule30/DoubleRelayLoopView.lean)
prove the simulation and the fixed detector at sites −64 through 72.
The only possible hit is at `13M+4`. On unedited inputs it occurs
when x<y or when x=y and the initial direction equals x modulo two.

### Independently reusable controls

Each odd normalization amount `w=2q+1<D` has two balanced increments,
one in each direction. [Loop.decisive](../../../Rule30/DoubleRelayLoop.lean)
shows that one changed bit at either such increment leaves q units in
each register, swaps the INC label, and selects the opposite direction
at every one of the w subsequent common tests. The next launch is
516 ticks later. It again satisfies the [live invariant](../../../Rule30/DoubleRelayLoopLive.lean).
The outbound pass index is `N−(2w²+q+w+1)` and the return pass index
is `N−(2w²+q+1)`. The function `loop_pass(x,y,q,late)` gives these
indices for late equal to zero and one. In pass k the single changed
site is `6M−480k−168` at tick `1040k+524`.

[Loop.Live.choose](../../../Rule30/DoubleRelayLoopSwitch.lean) works after
earlier changes too. `Loop.scheduled` and `Loop.sequence` compose
any subset of the `2 floor(D/2)` opportunities. The final branch
bit is the initial post-comparison bit XOR the parity of all the
changes. The fixed detector fires exactly for final bit zero.
The edits are diagnostic interventions. The unedited program retains
its comparison direction throughout the arithmetic rounds. Neither
the controls nor the quadratic clock provide a compiler for arbitrary
two-counter programs.

## A shared zero test selects copy or doubling

[RelayScale](../../../Rule30/DoubleRelayScale.lean) reuses the result of the first
transfer in a **common DECJZ X instruction**. Both paths reach this
same label at the same physical tick. On one path the program copies
D units from X to Y. On the other it doubles D units from Y into X.
The number of source instructions, final total and halting result all
differ. Here D is the absolute difference of the input amounts.

If D=2q+1 with q positive, changing **one cell** while the current
amounts are both q selects between these paths. The earlier increment
writes a direction. Subsequent increments retain it until all D units
are on one side. The common test then reads X=D or X=0. One path
ends at stop with `(0,D)`, the other at sink with `(2D,0)`.

For x=1, y=4 and X selected first, complementing site 7,392 at
tick 2,604 changes the following readings. No other edits are made.

| Tick | Ordinary | Earlier increment reversed |
|---:|:---|:---|
| 2,604 | payX (1,1) | payY (1,1) |
| 3,120 | moveX (2,1) | moveY (1,2) |
| 4,164 | **branch (3,0)** | **branch (0,3)** |
| 4,165 | | takeY (0,3) |
| 4,684 | copy (2,0) | twice (0,2) |
| 4,685 | | again (1,2) |
| 5,200 | takeX (2,1) | takeY (2,2) |
| 7,288 | stop (0,3) | sink (6,0) |
| 18,464 | detector hit | no hit at any tick |

The blank entries are intermediate ticks with no source instruction.
The first two commands below replay those runs. The third makes a
separate diagnostic change only at the later X-zero output.

```sh
python3 -m research double_relay 1 --scale 4
python3 -m research double_relay 1 --scale 4 --redirect 2
python3 -m research double_relay 1 --scale 4 --flip-branch
lake build Rule30.DoubleRelayScale
```

### Two separate causal checks

* [RelayScale.path](../../../Rule30/DoubleRelayScalePath.lean) and `RelayScale.decisive`
  start with any two independent natural inputs of odd difference at
  least three, in either order. In pass `k=min(x,y)+q`, the changed
  cell is at `6M−480k−168` at tick `1040k+524`. Both current readings
  have the same amounts and different INC labels. The theorem covers
  every decoded tick through the decision on both continuations.
* The common test occurs at tick `1040 max(x,y)+4` when D>0.
  With c the center of that pass, c+74 records the occupied side.
  The cell at c+72 is the X-zero output. [RelayScale.test](../../../Rule30/DoubleRelayScaleGate.lean)
  and `RelayScale.zeroResponse` show that changing c+72 alone preserves
  the current decoded configuration, returns a legal packet for the
  other arithmetic path after 1,036 ticks and reverses the fixed
  detector outcome. In the example this is site 6,672 at tick 4,164.
  This second intervention deliberately forces a test outcome
  inconsistent with the current X. The earlier balanced change gives
  two legal source continuations starting at the changed instruction.

### Program and encoder

The first part uses the comparison and pay instructions of Ferry
below. The zero exits from moveX and moveY now lead to the same
branch. The extra [instructions](../../../Rule30/DoubleRelayScaleProgram.lean)
are as follows.

| Label | Instruction | Successor after decrement or increment | Successor on zero |
|---|---|---|---|
| branch | DECJZ X | copy | takeY |
| copy | INC Y | takeX | |
| takeX | DECJZ X | copy | stop |
| takeY | DECJZ Y | twice | sink |
| twice | INC X | again | |
| again | INC X | takeY | |
| stop | HALT | | |
| sink | DECJZ Y | sink | sink |

`RelayScale.count` proves exact lengths from the common instruction through
the first stop or sink for D=2q+1. Copy takes 2D+1 source steps and
doubling takes 3D+2. [View.step](../../../Rule30/DoubleRelayScaleView.lean)
bounds each nonterminal instruction by 1,035 ticks. The extra
increment in each doubling pass takes its own tick.

[The encoder](../../../Rule30/DoubleRelayScaleInput.lean) uses Ferry unchanged
on unary heights `x+max(x−y,0)` and `y+max(y−x,0)`. This doubles
the surplus and reserves exactly D further passes. Their sum is
`2 max(x,y)`. The marker and the same stationary detector still work.
[RelayScale.exact](../../../Rule30/DoubleRelayScaleRead.lean) recovers all labels
and amounts from one present row with any finite right support bound.
`RelayScale.correct` and `RelayScale.pulse` give the full ordinary simulation and
all-time fixed detector guarantee. The ordinary acceptance condition
is the same as Ferry's, including equal inputs.

This is a fixed instruction table, with two successive transfers
and a fresh zero test between them. The amount allocated for the
second pass group is fixed by the two input heights. Reusing the
branch-dependent total for an arbitrary next instruction is open.

## One physical bit directs an unbounded transfer

[Ferry](../../../Rule30/DoubleRelayFerry.lean) is an ordinary two-counter
program on arbitrary natural inputs X and Y. It consumes one unit
from each while both are positive. When one runs out, the program
transfers the entire remaining amount into that emptied register.
The direction lives in a packet that survives every increment.

**A single physical edit changes which register receives the next
q+1 increments, for any positive q.** Start with any x,y whose
difference in magnitude is `2q+1`. At the middle increment the two
registers both contain q. The ordinary and edited rows differ at
one cell. Each decodes to the same two amounts with a different
INC label. One path ends at stop with `(2q+1,0)`. The other ends at
sink with `(0,2q+1)`. Neither path needs further edits.

For example, start at X=1, Y=6 and select X first. The sole change
in the second run is to complement site 5,856 at tick 3,644, **after**
the Rule 30 update producing that row and before the next update.

| Tick | Ordinary row | Row with that single change |
|---:|:---|:---|
| 3,120 | moveX (2,3) | moveX (2,3) |
| 3,644 | **payX (2,2)** | **payY (2,2)** |
| 4,160 | moveX (3,2) | moveY (2,3) |
| 4,684 | payX (3,1) | payY (1,3) |
| 5,200 | moveX (4,1) | moveY (1,4) |
| 5,724 | payX (4,0) | payY (0,4) |
| 6,240 | moveX (5,0) | moveY (0,5) |
| 6,248 | stop (5,0) | sink (0,5) |
| 16,176 | detector hit | no hit at any tick |

```sh
python3 -m research double_relay 1 --ferry 6
python3 -m research double_relay 1 --ferry 6 --redirect 3
python3 -m unittest discover -s tests -p test_double_relay.py
lake build Rule30.DoubleRelayFerry
```

### Ordinary instruction table

Let g select S (X for 0, Y for 1), with T the other register. Write
`end(g)` for stop when g=0 and sink when g=1. The table expands to
twelve labels in [Ferry.program](../../../Rule30/DoubleRelayFerryProgram.lean).

| Label | Instruction | Successor after decrement or increment | Successor on zero |
|---|---|---|---|
| first(g) | DECJZ S | second(g,+) | second(g,0) |
| second(g,+) | DECJZ T | first(1−g) | pay(1−g) |
| second(g,0) | DECJZ T | pay(g) | end(g) |
| pay(g) | INC S | move(g) | |
| move(g) | DECJZ T | pay(g) | end(g) |
| stop | HALT | | |
| sink | DECJZ X | sink | sink |

[View.step](../../../Rule30/DoubleRelayFerryView.lean) gives 1 through 1,035
ticks per nonterminal instruction. `Ferry.correct` relates source
halting to the fixed detector. The unedited program halts exactly on
`x<y` or `x=y and g=x mod 2`. The starting g is independent of both
registers.

### How the reversal works

There are n = max(x,y) active passes of 1,040 ticks and one terminal
decision. Each pass uses two 520-tick slots. At the start of pass k,
the center is c = 6M − 480k and the packet bit is at c+74.
Each slot selects one of two supplied bits using its incoming bit.
The four possible pairs give a constant zero, a copy, an inversion
and a constant one.

* Through the first depletion, slot one uses the two unary flags
  `[k<x]` and `[y≤k]`. Slot two copies the selected bit. This
  alternates the first register while both are positive and selects
  the empty register on the first unmatched unit.
* Every later active pass uses **two inversions**. These preserve the
  live direction for either choice. The entire remaining tape is the
  same in the two paths.
* At relative tick 524 the increment direction is the XOR of c−168
  and the complement of c−252. The first is the selector of the second
  slot. The second distinguishes a copy from an inversion. Reversing
  c−168 alone switches the next full packet, without changing the tape.
  [Ready.redirect](../../../Rule30/DoubleRelayFerryPath.lean) proves the legal
  continuation for both values and for every remaining transfer.

The balanced intervention occurs at pass `k=min(x,y)+q`, at tick
`1040k+524` and site `6M−480k−168`. `Ferry.justOne` identifies the
unique edited site. `Ferry.decisive` proves the two current readings,
every subsequent transfer, the final amounts and the all-time detector
condition. Away from this balanced point a reversal can also exchange
the two current amounts. Only the balanced claim keeps both amounts
fixed at the instant of reversal.

### What the observer reads

[The patch](../../../Rule30/DoubleRelayFerryInput.lean) starts at −66M and
has width 84M+139. Its alternating left exterior and blank right
exterior are fixed. With S=x+y, the compiler tries M=176S+12 and
uses M=163360S+20 if the clearance test fails. The residue of M
modulo 16 tells which formula was used. The final clock tail has
M−80n turns. A fixed 137-site detector at −64 through 72 sees the
only possible hit at `13M+4`.

[The timing marker](../../../Rule30/DoubleRelayFerryIndex.lean) gives M and
the present tick by the same two-front measurement as Choice.Index
below. Given any finite right support bound, `Ferry.current` uses
one present row. It counts the two remaining unary lengths by
computing finite cones and sets r to their maximum. Before transfer
these lengths are the two current operands. During transfer both
lengths give the remaining amount r, and the accumulated credit is
`2k+r−S`. The positive part of this expression is zero during
comparison. At a pay checkpoint the observer measures the upcoming
launch and subtracts the pending credit. The two physical selector
cells tell which register receives it.

[Ferry.exact](../../../Rule30/DoubleRelayFerryRead.lean) gives the full
configuration or no checkpoint at every tick through the decision.
The tests compare current-row readings on ordinary and modified runs
against a separate INC/DECJZ interpreter and check the single-cell
alignment with an independent orbit sampler.

The direction can control an arbitrarily long transfer. The number of
available transfers still comes from the initial unary inputs. This
construction has one comparison phase and one transfer phase. RelayScale above adds one
further comparison and a second transfer with two possible rates.

## Repeated conditional branches on independent natural inputs

[Choice](../../../Rule30/DoubleRelayChoice.lean) realizes a fixed two-counter
INC/DECJZ program with **two independent unbounded inputs and a
physical choice of the next instruction**. One Rule 30 run performs
all the branches. The initial instruction can be chosen independently
of the operands. On equal positive inputs, reversing a single selector
bit at **any** active pass reverses halting. This gives arbitrarily
many individually decisive branches in the same run.

### Source program

Let `g=0` select X first and `g=1` select Y first. Call the selected
register S and the other one T. Each row below stands for the indicated
instances of the [ordinary instruction table](../../../Rule30/DoubleRelayChoiceProgram.lean).
DECJZ decrements a positive register and leaves zero unchanged.

| Label | Instruction | Successor on a positive value or after INC | Successor on zero |
|---|---|---|---|
| entry(g) | INC T | test(g) | |
| test(g) | DECJZ S | spare(g,0) | spare(g,1) |
| spare(g,z) | DECJZ T | other(g,z) | sink |
| other(g,0) | DECJZ T | entry(1−g) | entry(1−g) |
| other(g,1) | DECJZ T | entry(g) | stop if g=0, sink if g=1 |
| stop | HALT | | |
| sink | DECJZ X | sink | sink |

The first decrement of T spends the extra unit. The second tests its
original amount. Each active pass brings both operands one step closer to
zero, with subtraction saturated at zero. A positive first test switches
the next instruction, and a zero first test repeats it. Starting with
`(x,y,g)`, there are `n=max(x,y)` active passes and one final pass on
zeros. The program halts exactly when

```
x < y   or   (x = y and g = x mod 2).
```

`Choice.View.step` proves a delay of 1 to 1,033 ticks per nonterminal
instruction. `Choice.correct` relates source halting to an eventual
fixed detector hit. `Choice.classification` proves the formula above.

### Physical lookup, feedback and intervention

One pass takes 1,040 ticks and moves the center 480 cells west. All
offsets below are relative to the *same* launch center c. A and g are
single cells. P and Z are two independent unary flags.

| Tick | Offset from c | Meaning |
|---:|---:|---|
| 0 | −13, −11 | P = [X > 0], Z = [Y = 0] |
| 0 | 74 | incoming g |
| 4 | 72 | selector g |
| 524 | −168 | A = Z if g=1, P if g=0 |
| 1,040 | −406 | next entry label bit A |
| 1,044 | −408 | next selector A |

Each pair of flags supplies one 520-tick slot. The next slot copies the
chosen result. [Ready.feedback](../../../Rule30/DoubleRelayChoiceGate.lean)
proves recovery of a legal 102-cell packet and the entire remaining
western tape after independently flipping the selector and the chosen
output. The flags in later slots are unchanged. The tape is just the
zipped unary inputs interleaved with copy slots. Its construction
never uses g or the route taken by the machine.

For active pass k numbered from zero, the absolute center is
`c = 6M − 480k` and the start tick is `1040k`.
[Ready.anyPass](../../../Rule30/DoubleRelayChoiceEdit.lean) gives the exact
response at **every** subsequent tick to either one-cell edit.
On equal inputs either edit reverses whether the detector ever fires.
On unequal inputs only the output edit on the last active pass reverses
that outcome. The theorem excludes extra pulses in the edited run.

### Reading an instruction and both registers

The four source checkpoints within a pass are at offsets 0, 5, 6 and
7 ticks. [Ready.labels](../../../Rule30/DoubleRelayChoiceRead.lean) identifies the
label from two phase cells at c+27 and c+28, a selector descendant,
and at most one flag. A change at tick 4, c+72 changes the register
choice at each of the next three checkpoints.
[Ready.recover](../../../Rule30/DoubleRelayChoiceDecode.lean) recovers the
label **and both full register values** from one current row and c.
For `B = floor(max(c,0)/480)`, the window from `c−1520B−13` to
`c+560B+75` suffices. The decoder computes finite Rule 30 cones within
that window to read the lengths of the remaining unary inputs. It
requires neither the instruction number nor the initial counts.

### Patch, detector and replay

[Choice.encoding](../../../Rule30/DoubleRelayChoiceInput.lean) puts a patch of
`72M+102` sites starting at `−66M` between a fixed alternating left
exterior and blank right exterior. Here `M = 80n+d`. The compiler tries
`d = 12+96n` and falls back to the proved clearance bound
`12+163280n` if necessary. A fixed 137-site detector on −64 through
72 fires at tick `13M+4` exactly on the halting inputs and at no
other time. Both choices of the initial instruction have the same
padding and differ only inside the packet.

[The shared tape compiler](../../two_feedback/overview/two_feedback_compile.py) builds a temporary
19-bit command sequence on a blank right side and performs one packed
inverse scan for the full western patch.
[Compile.exact](../../../Rule30/DoubleRelayChoiceCompile.lean) proves the packed
construction for any list of shielded commands. `Compile.recurrent`
specializes it to the 40-turn tapes. [Compile.single](../../../Rule30/DoubleRelayChoiceClear.lean)
proves that one clearance scan under the required margin is equivalent
to checking every suffix separately. Python also accepts other slot
lengths, including odd lengths, and raw 19-bit commands.

```sh
python3 -m research double_relay 3 --choice 3 --y-first
python3 -m research double_relay 3 --choice 3 --y-first --edit 0 0
python3 -m research double_relay 1 --choice 4
python3 -m unittest discover -s tests -p test_double_relay.py
python3 -m unittest discover -s tests -p test_two_feedback_compile.py
lake build Rule30.DoubleRelayChoiceCurrent
```

The first example gives one hit at 7,024. The second flips the first
selector and removes the hit. Use `--edit k 1` to flip the output of
pass k. Tests compare the four labels and both amounts on cropped
physical rows against a separate INC/DECJZ interpreter.

### Reading a snapshot without the center or time

[Choice.Index](../../../Rule30/DoubleRelayChoiceIndex.lean) adds **one isolated
1** at site `18M+138`. The new patch width is `84M+139`. The
instruction simulation and fixed detector continue to work on this
row. Let e be the rightmost 1, and let h be the rightmost 1 at or to
the left of `floor(e/2)`. Through the stop/sink decision, the outlying
marker and the original packet have separate fronts at e and h.
The original front starts at `6M+99` or `6M+101`, depending on g.
Both fronts advance one cell east per tick. Thus

```
M = floor((e − h − 37) / 12)
t = e − 18M − 138
k = floor(t / 1040)
c = 6M − 480k
```

[Index.exact](../../../Rule30/DoubleRelayChoiceCurrent.lean) proves that a
single snapshot gives the **source instruction number, label and both
register values** at each checkpoint and gives no result between
checkpoints. This covers every tick from 0 through `1040n+8`.
At offset 8, two cells at c−8 and c−1 distinguish completion from
an ordinary pass, and c+76 selects stop or sink. `Index.bounded`
proves that any symmetric crop from −b to b with b at least e suffices.
Values outside the crop may be arbitrary. The observer needs a
finite right support bound, as supplied by a finite row representation.

```python
from research.double_relay.overview.double_relay import choice_current, choice_indexed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

board = choice_indexed(1, 1, 1)
_, (bits,) = sample(board, [(1048, -5000, 10001)])
assert choice_current(Row(bits, -5000)) == (8, "stop", 0, 0)
```

The repeated branch chooses which register to increment and test
first. The net decrement of both operands at each pass is fixed.
The run length grows with the inputs. There is no simulation here of
arbitrary counter programs or of feedback-controlled unbounded growth.

## A stored joint-zero result reverses a B update

[Rule30.Double.Relay.Carry](../../../Rule30/DoubleRelayCarry.lean) proves a
two-counter program with a **physical feedback path from C to B and
back to C**. The two Rule 30 launches differ at one cell. After two
commands they have the same phase and signed counters. A saved zero
test makes one B increment and the other decrement. The increment
returns B to zero and changes the next C debit.

[Rule30.Double.Relay.Steer](../../../Rule30/DoubleRelaySteer.lean) extends this
to **physical increments and decrements of both signed registers**.
A single unedited run reverses B from −1 to 0, then C from −1 to 0.
The C return has a fixed detector. Four separate one-cell changes can
each remove that event forever.

## Program with one bit of memory

Each instruction takes 64 ticks. K is a Boolean, and square brackets
convert a Boolean to 0 or 1. All right-hand sides use old values.

```
A' = (A - 1) mod 16
B' = B - [A ≠ 0] + 2[K]
C' = C - (if B = 0 then [C ≠ 0] else B mod 2)
K' = [B = 0 and C = 0]
```

The two histories are indexed by a=0,1. At date -32n the state is
`(A,B,C,K) = (0,30n,16n+1+a,0)` for any natural n. At date zero
the inputs have C=1 and C=2. The same physical row moves through
all commands without replacing any cells.

| Tick from date zero | A | B, C, K on the unit input | B, C, K on the two-unit input |
|---:|---:|:---|:---|
| 0 | 0 | 0, 1, 0 | 0, 2, 0 |
| 64 | 15 | 0, 0, 0 | 0, 1, 0 |
| 128 | 14 | −1, 0, **1** | −1, 0, **0** |
| 192 | 13 | **0**, −1, 0 | **−2**, −1, 0 |
| 256 | 12 | −1, **−2**, 0 | −3, **−1**, 0 |

The fourteen-site detector `11100101001101` recognizes B returning to
zero while C is negative. It fires exactly at tick 2048n+192 on the
unit branch and never on the other. This differs from the earlier
eleven-site joint-zero test. Both are fixed at site zero.

### Causal checks

* At tick 65 the second joint gate writes s at site 9. On the ordinary
  run s=a. Changing only this site on the unit branch eliminates the
  later detector event forever. `Carry.response` proves the complete
  event schedule from either choice of the successor cell.
* At tick 128 sites 20 and 26 hold s and NOT s. With the earlier gate
  forced either way, flipping **either one** of these sites separately
  leaves both current signed amounts unchanged and changes the next B
  from −2s to −2(1−s). `Carry.route` proves these eight comparisons.
  The check concerns the next B. It does not impose any condition on C
  after these additional flips.
* At tick 192 B is −2s and C is a−s−1. When s=0, B is back at zero.
  The next gate appears at site 9 on tick 193. Its level u controls
  the next C debit. If s=1 the debit is zero because B is even and
  nonzero. In all six relevant comparisons the final values are
  `B = −2s−1` and `C = a−s−1−[s=0 and u=1]`.

The six comparisons cover both inputs and both gate levels at each
enabled later visit. All return to the same period-155 left clock by
tick 256. The marker cannot occur between commands or after tick 256.
The comparisons diagnose dependencies. Only the ordinary histories
are claimed to satisfy the infinite source relation.

### Physical encoding

At date zero the right half-line and sites -128 through -1 are the
unit/two-unit pair below. Prepend the shared 128-bit word
`9375f4b0c6ac674e88dcc156067ff7e2` on sites -256 through -129, with
the low bit at -256. Advance this packed word through tick 256,
attach the Decade clock below site zero and use the signed inverse to
prepare the earlier rows. The full launches still differ only at
site 18.

The same nine stationary sites decode both signed amounts on every
row of the table, including the forced comparisons. Write x[j] for
the raw cell at site j.

```
if x[9] OR (x[8] AND x[27]):
    if x[17] OR x[27]:
        B = -3 if x[75] else -1
    else:
        B = -2
else:
    B = 0

C = 0 if x[10] is low
    otherwise magnitude 1 if x[18] else 2, negative if x[11] XOR x[56]
```

For the ordinary rows K is high exactly when the marker reports C
alone and site 26 is high. `Carry.store` proves that this stored level
is the previous enabled active-low gate output, inverted. The moving
port continues to provide the same phase and B parity as in the
unit/two-unit program. On the unit branch its C parity is inverted
before the first and beyond the fourth command. The final 90 cells
and their address identify the branch and date. `Carry.recover` uses
these for the general decoder, replacing the signed amounts by the
local readings in the table.

## A signed direction for the C update

Steer keeps the rules for A, B and K. When B is zero, C now steps
towards zero. The update for nonzero B is unchanged.

```
C' = C - (if B = 0 then sign(C) else B mod 2)
```

The date −32n states are still `(0,30n,16n+1+a,0)`. For this program
replace the preceding 128-bit word by
`9375f4b0c6ac674e204d6cf16ae5b669` and recompute the left extension.
The two new launches again differ only at site 18. At every signed
tick t the entire strip of sites j ≥ t−192 agrees with Carry, so the
same stationary taps read the first three commands. The table changes
only at its last row. At tick 256 the unit branch now has B=−1 and
**C=0**, while the two-unit input still gives B=−3 and C=−1. The same
nine sites read both amounts through tick 256.

Whenever B=0 the current cell at site 19 is exactly `[C>0]`. The
successor cell at site 9 gives `[C≠0]`. The latter enables a signed
unit change, with site 19 high selecting decrement. On the ordinary
unit branch the state at tick 192 has B=0 and C=−1. Vary these two
cells independently and evolve all other cells normally.

| Tick 192 site 19 | Tick 193 site 9 | B at 256 | C at 256 |
|---:|---:|---:|---:|
| 0 | 1 | −1 | 0 |
| 1 | 1 | −1 | −2 |
| 0 | 0 | −1 | −1 |
| 1 | 0 | −1 | −1 |

The first line requires no edits. Changing site 19 leaves both
current amounts and the natural successor gate intact. Both ordinary
inputs and the unit input with the tick-65 gate forced high yield six
distinct experiments in total when combined with the four rows above.
In all six, no extra marker appears between commands. The entire
period-155 west clock returns at tick 256 and suppresses all future
markers.

The fifteen-site detector `111001010101110` at site zero recognizes
phase 12 with C=0 on these ordinary histories. It fires exactly at
tick 2048n+256 from the date −32n unit launch. The two-unit trajectory
never triggers it. On the unit input, **each** of the following changes
made alone removes the completion event forever. Ticks are relative
to date zero.

| Tick | Site | Effect |
|---:|---:|---|
| 65 | 9 | The earlier joint test bypasses the return to B=0. |
| 128 | 26 | The stored bit changes while B and C stay fixed. The next B becomes −2. |
| 192 | 19 | The direction changes from increment to decrement. |
| 193 | 9 | The enabled change of C is suppressed. |

The stored-bit edit is a separate detector check outside the six
gate experiments. It can also disturb the following C and flags.
Only the two unedited trajectories are used in the source simulation.

## The two-debit program without the extra bit

[Rule30.Double.Relay.Family](../../../Rule30/DoubleRelayFamily.lean) gives a
64-tick instruction whose C debit depends on a zero test. Two independent
naturals n and m give phase-zero launches with **B = 30n and C = 16n + 2m**.
The first two B-zero commands run on the same Rule 30 trajectory. The first
gate changes the next C register, which supplies the second gate's input.

All right-hand sides below use the old values. Square brackets denote a
Boolean converted to 0 or 1.

```
A' = (A - 1) mod 16
B' = B - [A ≠ 0]
C' = C - (if B = 0 then [C ≠ 0] else B mod 2)
```

At date 0 the registers are `(0,0,2m)`. Starting 32n commands earlier, the
eleven-site joint detector fires exactly at ticks 2048n and 2048n+64 if
m=0 and never if m>0. At every date, a later C-zero event and 98 cells at
the right edge suffice to recover the ordinary simulated state. The live
decoder also reads the C value at the station from its local wires.

## A one-cell edit decides eventual detection

[Rule30.Double.Relay.Pair](../../../Rule30/DoubleRelayPair.lean) gives the same
instruction on C=1 and C=2, two infinite rows differing only at site 18.
The marker and both zero flags on the initial row are identical. The
first joint test produces 1 in both cases. That debit writes C=0 or C=1,
which makes the second joint test yield 0 or 1.

| Input | First answer at tick 1 | C at tick 64 | Second answer at tick 65 | C at tick 128 | All joint-zero events |
|---|---:|---:|---:|---:|---|
| C=1 | 1 | 0 | 0 | 0 | Tick 64 |
| C=2 | 1 | 1 | 1 | 0 | None |
| C=1, first answer flipped | 0 | 1 | 1 | 0 | None |

In the last row, change **only site 9 of the tick-1 row** and run Rule 30
unaltered forever. This single change suppresses the sole joint-zero
event. It also reverses the second debit. The two C=1 runs end with the
same signed registers and different event histories. `Pair.decisive`
proves the difference in eventual detection. `Pair.response` characterizes
all ticks from the edited or unedited successor.

Write a=0 for the unit input and a=1 for two units. At date -32n the
launch is `(0,30n,16n+1+a)`. The unedited joint event occurs precisely
when a=0 and the elapsed time is 2048n+64. The fixed program and its
terminal clock also work with either answer independently forced.
For levels r and s the three C amounts are `1+a, 1+a-r, 1+a-r-s`, and
the second answer before any edit is `a OR (NOT r)`.

| Sites at date zero | Little-endian packed word |
|---|---|
| -128 through -1 | `1b1eafa5f5d99d5d98ef27d75f2c4344` |
| 0 through 107 | `804e37c831fd28277aaaaaab4a7 + 262144*(1-a)` |
| Above 107 | All zero |

The unit pair uses sites 10 and 18 for nonzero and parity and the XOR
of sites 11 and 56 for the sign of a nonzero value. The same decoder
reads all eight forced comparisons. At tick 128 sites 146, 136 and 72
carry `a`, `a XOR r` and `NOT s` respectively. The final 90 cells
recover the branch on ordinary rows. Before date 0 the moving C tap
is complemented for the unit input, with the correction determined by
this suffix. The upper 28 cells evolve exactly as for the earlier C=2
program. As in the other runs, the B and C debits are read directly
from the controller and station.

## The zero and two-unit pair

The [basic pair](../../../Rule30/DoubleRelay.lean) consists of m=0 and m=1.
For each input bit `a = m`, date 0 means `(A,B,C) = (0,0,2a)`. Date -32n
has `(0,30n,16n+2a)` for any natural n. At dates 0, 1 and 2 the physical
outcomes are as follows.

| Date | Tick | A | B | C for a=0 | C for a=1 | Enabled zero flags for a=0 / a=1 |
|---:|---:|---:|---:|---:|---:|:---|
| 0 | 0 | 0 | 0 | 0 | 2 | both / B |
| 1 | 64 | 15 | 0 | 0 | 1 | both / B |
| 2 | 128 | 14 | -1 | 0 | 0 | C / C |

Both source histories merge at date 2. The initial states with a=1 show
why a mask indexed by A is insufficient even for one history. Dates 0 and
32 have identical phase and B parity, yet their C debits are 1 and 0.
The theorem `not_masked` excludes every fixed 16-bit table of the earlier
[double counter](../../double/counter/README.md) form.

## Physical circuit

At date 0 the two infinite rows differ at **site 10 only**. In the
following hex words the least significant bit occupies the leftmost
site of each interval.

| Sites | Word |
|---|---|
| -128 through -1 | `4c3e6a65edf35df0829e0e8a532700ae` |
| 0 through 107 | `804e37c831fd28277aaaaaab0a7 + 1024*a` |
| Above 107 | All zero |

The 28-ray upper controller starts at `j = 80 + 64*i` on command date i.
Its phase and B parity are unchanged from the unmasked construction.
B parity is at j+1. B's debit is the OR of the two cells at j+65 and
j+66 after 63 ticks. Away from B zero, the C parity tap is on ray j
at the calibrated phase delay, and B parity is the C debit. At B zero,
the upper controller keeps its C slot even and the actual C parity is
on site 18.

At the station the marker `111001010` on sites 0 through 8 enables two
active-low zero flags at sites 9 and 10. With B zero the next site 9 is
exactly the nonzero bit of C. This happens at ticks 1 and 65. On each of
the three rows at ticks 0, 64 and 128, a single fixed decoder reads
signed C from the same cells, including the diagnostic runs below.

* Site 10 low means zero.
* For a nonzero value, site 18 high selects magnitude 1 and low selects 2.
* The XOR of sites 26 and 32 is the negative sign bit.

For this pair the marker occurs only at ticks 0, 64 and 128 in the
unedited signed trajectory. Starting at date -32n the eleven-site joint detector fires
exactly at ticks 2048n and 2048n+64 if a=0, and never if a=1.

## Causal comparison

The ordinary run has no edits. To test the causal role of either answer,
set just site 9 **after** tick 1 to r or after tick 65 to s, leaving all
other successor cells intact. In every combination the same decoder gives

```
C(0)    = 2a
C(64)   = 2a - r
C(128)  = 2a - r - s
gate at tick 65 before any second edit = [2a - r ≠ 0]
```

For example, on the zero input, overriding only the first answer to 1
gives `0 → -1 → -2`. The ordinary second answer changes from 0 to 1.
The middle marker changes from joint zero to B zero, and the final C
marker disappears. Thus the output controls both a register write and
the following test. Forcing both levels independently gives all eight
experiments, including a case where the second debit is withheld.

The interventions preserve every site at or above 74 on the middle row
and 138 on the terminal row. The same rightmost address and upper port
therefore apply in all comparisons. The terminal row also carries a
separate record of the entire experiment.

| Site at tick 128 | Level |
|---:|:---|
| 138 | NOT a |
| 136 | a XOR r |
| 72 | s XOR (a AND r) |

These three levels distinguish all eight histories. Every comparison
restores the common period-155 left clock at tick 128. No marker occurs
between the three command rows or at any later tick.

## Larger station amounts

For m ≥ 2 keep the positive input head and use
`4c3e6a65edf35df09e093293d9cbc913` on sites -128 through -1.
The two 64-bit halves separate the jobs of the two instructions. The
first half, on sites -64 through -1, stays identical for every m.
The new lower half suppresses the marker at tick 128 since C is still
positive. For all forced levels r and s, the same four local wires now
encode residuals `2, 2-r, 2-r-s`. Adding the constant high amount
`h = 2(m-1)` gives the signed sequence `2m, 2m-r, 2m-r-s`. At date 2,
when the marker is absent, site 10 describes the low residual only.

After date 2 the ordinary state follows the unmasked parity program
from `(14,-1,h)`. Append 64-bit guarded slots below the two live
commands to signal all its later zero events. The high controller is
untouched. If L counts commands from date 2 to the final event and
`u = max(0,m-1)`, the kernel-checked bounds are

```
2u ≤ L ≤ 32(floor(u/8) + 1).
```

For example, m=9 gives C=18 at date 0. The B-zero markers occur at
dates 0 and 1. The three C-zero markers occur at dates 32, 33 and 34.
No other tick carries the marker.

To recover m, the same 98-cell suffix as in the basic pair gives the
bit `[m ≠ 0]`. Read any C-zero date j ≥ 2 from the ordinary trajectory.
Run the **source** parity program from `(14,-1,0)` for j-2 commands.
Its final C is minus the high amount, because the two trajectories have
the same phase and B. On the positive branch m is one plus half that
amount. The zero branch gives m=0 directly. This works for every signed
row, using the signed inverse when a needed marker has passed.
`family_decode` implements this procedure with a bounded search.
The local forced comparisons hold the original high amount fixed.
The subsequent guarded slots are certified on the ordinary trajectories.

## Construction and checks

The 128 command bits were found by searching moving rows. A packed
right strip w updates by `H(w) = w XOR ((w >> 1) OR (w >> 2))`. In
this frame each bit column depends on only itself and the two columns
above it. This permits choosing lower input bits while keeping already
chosen higher columns fixed. The finite verification in
[DoubleRelayCore](../../../Rule30/DoubleRelayCore.lean) checks the resulting
words with kernel reduction. It does not rely on the search.

To prepare any signed date, advance the displayed 236-bit word in the
moving frame by 128 ticks. Append the later slots if needed and attach
the Decade clock below site 0. Use the signed inverse or forward
evolution from this terminal row.
[DoubleRelayRows](../../../Rule30/DoubleRelayRows.lean) proves that the two
preimages at date 0 differ only in the input cell. The unedited rows
have a rightmost one at `107+64*i`. Its absolute address gives the date.
The final 98 cells suffice to recover the input bit even after the
source histories merge. Advance the earlier of this suffix and the
known date-0 suffix to their common date, then compare them. The
rightmost disagreement between histories stays exactly 97 sites below
the edge. At the station the live decoder takes C from its four local
wires, so it also reads the altered register in the comparisons.

The Lean results are in namespace `Rule30.Double.Relay`.

| Statement | Lean declarations |
|---|---|
| Unbounded launches, source transition, mask exclusion | `early`, `advance_state`, `not_masked` |
| One input-cell difference, both physical answers | `independent`, `gates` |
| All eight register outcomes, reuse, separate record | `alternate`, `intervention`, `reuse`, `retained`, `log` |
| Exact silent intervals, final clock and future | `between`, `terminal`, `silent` |
| Both tails, whole-row evolution and controller | `left`, `rightmost`, `forever`, `controller` |
| Ordinary state recovery, history after merging | `recover`, `from_suffix`, `different` |
| Physical debits, parities, all-tick reports | `physical`, `parities`, `track`, `times` |
| Restricted simulation and halting equivalence | `simulation`, `halts` |

The extension in `Rule30.Double.Relay.Family` proves `early`, `step`,
`intervention`, `physical`, `parities`, `track`, `times`, `recover`, `size`,
`halts` and `launch` for all m. Its two-sided simulation includes both
members of the single-cell pair.

The unit pair adds `Pair.independent`, `Pair.control`, `Pair.switch`,
`Pair.alternate`, `Pair.log`, `Pair.response`, `Pair.decisive`,
`Pair.physical`, `Pair.parities`, `Pair.track`, `Pair.times`,
`Pair.recover` and `Pair.halts`.

The feedback program adds `Carry.independent`, `Carry.route`,
`Carry.feedback`, `Carry.store`, `Carry.fork`, `Carry.physical`,
`Carry.track`, `Carry.response`, `Carry.decisive`, `Carry.times`,
`Carry.recover`, `Carry.halts` and `Carry.launch_halts`.

The signed program adds `Steer.independent`, `Steer.shared`,
`Steer.directions`, `Steer.switch`, `Steer.measure`, `Steer.terminal`,
`Steer.track`, `Steer.detected`, `Steer.bypass`, `Steer.carrier`,
`Steer.veto`, `Steer.times`, `Steer.physical`, `Steer.recover`,
`Steer.halts` and `Steer.launch_halts`.

```sh
lake build Rule30.DoubleRelayFamily Rule30.DoubleRelaySteer
python3 -m research double_relay 0 --steer --start -1 --commands 6
python3 -m research double_relay 1 --steer --start -1 --commands 6
python3 -m research double_relay 0 --carry --start -1 --commands 6
python3 -m research double_relay 1 --carry --start -1 --commands 6
python3 -m research double_relay 0 --pair --start -1 --commands 4
python3 -m research double_relay 9 --start -1 --commands 36
python3 -m research double_relay 1 --start -32 --commands 65
python3 -m research double_relay 0 --backend python
python3 -m unittest discover -s tests -p test_double_relay.py -v
```

The tests include a separate scalar Rule 30 implementation of all
sixteen intervention cones for the two pairs, a comparison of complete
successive patches plus one left period, and direct sampling of signed
histories. A single continuous sample checks the detector for 1,024 ticks
with and without the edits in `Pair.decisive` and `Carry.decisive`. The
scalar check also covers all six carry comparisons and both individual
control flips on the intermediate rows. For Steer it checks the six
direction and gate experiments, including the 256 western cells in
the affected cone. Separate samples check each of the four isolated
completion vetoes.

## Scope of the signed-register results

Without the extra bit, for nonnegative B divisible by 30, the
phase-zero launches cover every even C at least 16(B/30), and
C=16(B/30)+1. With the extra bit the covered inputs are the unit
and two-unit branches. B and C can each return to zero on the unit
branch. The tests with imposed gate outputs establish causal dependence, including a changed second test on the zero and unit
inputs. For the larger family they do not establish that a forced
execution can keep using the original later event schedule.
Arbitrary signed operand pairs, unbounded repetition of the feedback
cycle and branch-controlled changes to the sixteen-phase clock remain
open. This result does not prove universality.
