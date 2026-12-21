# Four writable labels behind an unbounded count

One 15-tick clock can carry an arbitrary number of whole periods,
a ten-tick lead, then one of four markers. The labels A, B, C and D
are writable. A command may change the label, change the number of
periods, or return a single Boolean marker for another instruction.
A periodic supply keeps the program running on one Rule 30 orbit.

## Instructions

The four letters in the image column give the next labels for
A, B, C and D in that order. The pulse count is unchanged except
for C on incoming label D.

| Code | Image | Rays | Ticks |
|---|---|---:|---:|
| S | ADCB | 60 | 45 |
| T | CDBA | 235 | 176 |
| C | DCAB | 690 | 511 |
| M | BABC | 244 | 182 |

S and T generate every permutation on the four labels. M merges two
labels. Together these three instructions give all 256 maps without
altering the pulse count. The longest table entry uses nine
instructions. Four programs that keep the label fixed use the same
1,810 rays and 1,350 ticks. Each adds exactly one pulse in the
indicated case.

| Increment when the incoming label is | Program |
|---|---|
| A | STSTSCTT |
| B | STSTSTTC |
| C | STSCTTST |
| D | STSTSTCT |

There are two direct exits. One returns high on A and C. The other
returns high on every label except B. A map followed by the first
exit implements any Boolean predicate of the label, retaining the
entire count. A following MINUS word can then add that answer to
the count. A separate zero-test adapter consumes the count and
re-enters the four-label processor.

## Physical representation

At tick `t`, ray `n` is physical site `t − n`. The external trace
reader samples the two cells immediately east of the ray on
successive ticks. It encodes a pair as trit 2 when the first bit
is high and otherwise uses the second bit. In chronological order
one period reads `212012121212020`. After the whole periods and the
next ten trits, the following endings identify the label.

| Label | Admissible endings |
|---|---|
| A | `02020202002` |
| B | `020012122012121212` |
| C | `020202122121` or `020202122202` |
| D | `020012202121221212` |

The two possible endings for C matter. The local verifier tracks a
finite set of admissible endings at each cut. If a future trit is
undetermined, every legal extension must lead to a permitted ending.
A successful check therefore covers both representations in every
later instruction, including on a nonperiodic instruction sequence.

The stand-alone loader reaches the first label at tick 891, ray 1,223.
The first data bit occupies site −2. A disjoint field selects a second
bit by choosing one of two equal-length words. The initial labels in
binary order are A, B, C and D. The elapsed time modulo 15 determines
the phase in which each subsequent word is placed. The loader,
the command stream and both backgrounds are specified at time zero.

## Two positive copies per instruction

A binary instruction spans 2,626 rays and takes 1,965 ticks. Zero
gives image CADB and one gives ACDB. Only offsets 222 and 225 of the
initial record change. Both are copies of the instruction bit.
Every other site of this field is fixed. Thus separate instructions
can use independent operands. The two sites for instruction `k` are

```text
−(1223 + 2626 k + 222)   and   −(1223 + 2626 k + 225).
```

The binary instruction has a 512-ray input field and a common
1,524-ray return, followed by STST to restore the clock phase.
The [binary compiler](bobbin_relay_rail_twin_quartet_binary.py)
synthesizes all 576 ordered pairs of permutations using eleven
instructions. Each instruction is a constant or a positive copy of
the selector. Fixing the second loader field low and using the four
instructions `y0y0` initializes the two bits with positive copies
alone.

A repeating `p`-bit suffix gives a literal western background of period
`2626 p`. Choosing the same suffix for the whole input family fixes
both backgrounds. The eastern background is blank.

## Live input from the eight-state processor

The [feed](../../track/spool/spindle_portal_shade_latch_rotor_feed.py)
starts from the arithmetic input and a fixed script on the
[eight-state register](../../track/spool/spindle_portal_shade_latch_rotor.md).
Suppose the generated predicate becomes a Boolean marker at tick
`T`, ray `D`. Place `B = ceil(T/120) + 1` MINUS words before the
four-state load. The four-state tape starts in phase four at
initial ray `D + 713 B`. This section of the initial row is independent
of the predicate result. Conversely changing its program cannot
change the earlier computation.

At tick `T + 495 B + 887`, ray `D + 713 B + 1201`, the first label
contains the generated predicate as its high bit and the second
loader field as its low bit. The upper count is `B` on a high predicate
and zero otherwise. The input sites above shift by the difference
between this ray and 1,223. Each step still occurs on the original row.

## A recurring update chosen by the new parity

The [weighted stream](bobbin_relay_rail_twin_quartet_weight.py)
starts with the low field fixed to zero. Two fixed high instructions
map the initial A or C to A or B. Write A as parity zero and B as
parity one. After every binary instruction run the seven fixed gates
`STTTCTS`. The new state obeys

```text
parity(k+1) = parity(k) XOR input(k)
count(k+1)  = count(k) + parity(k+1).
```

This uses the parity computed by the current instruction. A complete
instruction has 4,376 rays and 3,270 ticks and retains the same
positive input offsets 222 and 225. An all-high background toggles
the control forever. After every two instructions it restores both
the control and the unread supply, with one additional pulse. For
the stand-alone machine this gives count `k` at tick `4821 + 6540 k`,
ray `6475 + 8752 k`. The repeating part starts at ray 6,475 and has
period 4,376 from initialization. In the combined machine the parity
starts at the generated predicate, and the count starts at the result
of the MINUS interval.

There is a literal reading rule for a general cut at tick `t`, ray
`n`. Sample ray `n−2` at times `t + 15r + 10` for successive `r`
starting at zero. The first low occurs at exactly the count `i`.
On ray `n−1`, offsets 13, 16 and 18 after tick `t + 15i` test
membership in {A,C}, {D} and {B,C,D} respectively. On the weighted
stream the last reading is the parity bit. The observations do not
modify, enable or stop any operation.

## Return to the eight-state processor

A finite weighted field can end with a new eight-state program.
If its last count and parity are `i,p`, the pair exit supplies the
complement of `p`. PLUS adds a pulse on low, so the next register
reads `min(i+p,3)` and a fixed flag. The complete nine-cell frame
appears 770 ticks and 1,064 rays beyond the last weighted port.
This is a destructive use of the count. The initial row for the
return depends on the scheduled arrival time, the new flag and
the program. It is independent of the earlier results and operands.

For zero initial parity and count, the two input bits 00, 01, 10,
11 give sums 0, 2, 3, 1 respectively. All four possibilities survive.
Arbitrary eight-state maps can follow. The final predicate then
controls every increment on the common phase-seven 713-ray stock.

## Neutral synchronization and positive inputs throughout

The [compact version](../../track/spool/spindle_portal_shade_latch_rotor_bits_cycle.py)
starts on three independent positive inputs `x,y,z`. After the first
eight-state program, let `v` be its predicate. The entrance converts
`v` to A or C at zero count, at some time `t` and ray `n`. Both
branches keep count zero through a synchronization interval.
Consequently each branch can use the full range of the next register.

The supply in this interval repeats the 60-ray swap. Looking back
`i` ticks from the entrance discards only `15 + 4i` rays before
one of three known periodic words remains. Each word advances to
the next after discarding four rays in an inverse scan, regardless
of the incoming carry. Cutting the supply after
`B = 2 (floor(t / 30) + 2)` swaps thus gives a known history at the
cut. Executing those swaps takes `45B` additional ticks and preserves
the count and label on all four states. The next field can be
prepared on the original row entirely independently of `x,y,z`.

In particular, two positive inputs `a,b` after that interval supply
the class `(v XOR a) + 2 (v XOR a XOR b)` to the second eight-state
register. For each value of `v` all four classes occur. The low
and high digits are the two successive prefix parities. The first
three inputs occupy fixed sites, each further operand is copied to
two other sites, and every remaining site is constant for a fixed
program. The terminal flag is part of that fixed program.

## Independent input pairs and programmable scores

One four-label register suffices for a writable three-state
controller. At each step the programmer can specify a separate
next state and score bit for **every** combination of the current
state and two positive input bits. The register keeps the next
state. The pulse count increases by the score bit.

The fourth label is temporary storage. For a single input pair,
twelve positive slots can perform any even permutation of the four
labels on that pair and the identity on the other three pairs.
Four such words in succession select independent permutations on
all four pairs. Two ordinary words implement the fold D into C
while fixing A, B and C.

| Word | Rays | Ticks | Score |
|---|---:|---:|---|
| `TTSTTTMTTSTS` | 2,304 | 1,725 | zero |
| `CSTMCS` | 1,979 | 1,470 | one on D, zero otherwise |

Five routing rounds suffice, using the scoring fold in rounds
one, three and five. For each input pair there are six possible
actions on each of three states. All 216 assignments are covered
by the verified table. Each step consumes 640,785 initial rays
and 479,460 ticks. Changing the two inputs only changes positive
copies in that step. A finite program can end in a fixed
three-state action repeated on a periodic background. The final
computed state and the full count enter the repeated action.

In the replay, write each rule as four triples in order 00, 10,
01, 11. The digits 0, 1 and 2 select A, B and C. Add three to
the digit to score. The last two digits of an instruction are the
input bits. This example starts in C, stays in C with one pulse
and enters the repeating action 123. Its first visit there gives
A with two pulses.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_quartet_transducer 2 30144204513201 --repeat 123 --rounds 1
```

The repeated controller can use its own state to select the next
action. Its count grows without a fixed limit when its recurrent
state cycle scores. Its transition rule cannot directly inspect
that count.

## Addition with a live carry

A shorter specialized schedule adds two positive bit streams,
least significant bit first. The two input slots X and Y take
their operands from disjoint raw sites. The word
`XSXSYYYTTT` puts the total of the two bits and the incoming
carry into B, C, D or A for totals zero through three. The next
word `TTTCCMSMTSTT` scores the low bit and passes the high bit
as the next carry. A full step uses 17,353 rays and 12,975 ticks.
At offsets 222, 225, 2,908 and 2,911 the raw word contains X.
At offsets 5,594, 5,597, 8,220, 8,223, 10,846 and 10,849 it
contains Y.

With incoming count `i`, the sum bit appears on ray 13,954 from
the start of the step at relative tick `10,443 + 15*i + 13`.
This is an external reading whose date depends on the incoming
count. After any number of steps the lower sum bits and the last
carry give the exact binary sum. The pulse count has increased by
the number of ones in the lower sum bits.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twin_quartet STSTSCTT --data 0 --flag 0
python -m research.bobbin.relay.bobbin_relay_rail_twin_quartet_binary 011010 --period 10
python -m research.track.spool.spindle_portal_shade_latch_rotor_feed 110 1 APAA 0x10 010
python -m research.bobbin.relay.bobbin_relay_rail_twin_quartet_weight 100110 --period 1
python -m research.bobbin.relay.bobbin_relay_rail_twin_quartet_weight 010 --rotor 110 1 APAA 0x10
python -m research.track.spool.spindle_portal_shade_latch_rotor_feed_return 01 0 35476102 0x10 --tables --first 110 0 APAA 0x10
python -m research.track.spool.spindle_portal_shade_latch_rotor_bits_cycle 1 0 1 APQTR 0x10 01 0 QTA 0x42
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twin_quartet*.py'
python -m unittest tests.python.track.test_track_spool_spindle_portal_shade_latch_rotor_feed
```

In the feed replay the eight-state register ends at 4. The predicate
is high. The four-state register starts in C with 19 full pulses at
tick 12,351, ray 17,736. The first three commands send C through
D, B and A. The remaining program repeats 10. Changing the first
flag to zero leaves the entire second program in place and starts
that program in A with no pulses.

## Lean certificates and limits

The quartet modules use the prefix `Rule30.BobbinRelayRailTwinQuartet`.

| Endings | Main statements |
|---|---|
| Fork, Pass, Gate | Legal-trit case splits, composition and label representation |
| SwapA–D, TurnA–D, CarryA–D, MergeA–D, Run | Physical transitions, pulse increments and exact continuations |
| Table, Sync | Arbitrary label maps, synchronized conditional increments and two-input initialization |
| Phase, Stream | Initial phase, preservation under a whole pulse and unbounded prepared streams |
| Port, PortEnter, PortPair, PortSingle, Start, Read | Entry and exit, computed predicates and count updates |
| Pin, PinSchedule, PinSlot, PinAlgebra | Positive initial sites, periodicity, continuation and logical action |
| PinLowA–D, PinHighA–D, PinBackA–D, PinRun | Both physical actions on all markers, the common return and every command boundary |
| PinChoice, PinWeight, PinWeighted, Sample | All 576 pairs, weighted updates, autonomous repetition and literal output cells |

Line, Lines and LineWall prove the two-input wiring, common
schedules and literal periodic exteriors. Adder and AdderRun
prove the bit equations, binary value and physical readings.
Corner and Routing prove the conditional even permutations and
the two folds. Transducer, TransducerRun and TransducerWall
prove the compiler, its repeated use with independent operands
and its autonomous periodic continuation.

The Closure, ClosureForm and ClosureRun modules give finite
weighted programs with an arbitrary terminal field. Neutral and
NeutralRun prove the three-phase scan and the forward identity.

Under `Rule30.TrackSpoolSpindlePortalShadeLatchRotor`, the modules
FeedSync, FeedBuffer, Feed, FeedProjection and FeedRun prove the
synchronization bound, the count through that interval, the
whole-row wiring and the execution of the later program.
FeedOpen and FeedClose retain the exact input sites when appending
an arbitrary next program. FeedReturn and FeedCycle prove the
second eight-state execution, final predicate and repeated updates.
Neutral, BitsDrive, BitsField, BitsWiring and BitsCycle give the
count-preserving handoff, full positive wiring and the same terminal
guarantees for the compact version.

The scripts are prescribed. The one-way stream and its unbounded
count leave open how to select a new program from stored unbounded
data. Reading the label at moving ports is an external diagnostic.
These observations supply no intrinsic halt detector. The four-label
permutation group is solvable. This result alone gives no new
prediction hardness or universality claim.
