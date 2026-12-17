# A mutable low digit in a two-counter loop

In this [ordinary two-counter program](../../../Rule30/DoubleRelayRadixProgram.lean),
each round starts at exactly the same instruction `check0` with X=0.
Only the value of **Y** distinguishes the returning configurations.
The program divides Y by two and corrects the low base-four digit of
the quotient. A physical cell chooses the correction. That digit
controls the next transfer and empty test on the same Rule 30 orbit.

## A one-cell example

Start at (0,22) or (0,23). The two rows differ only at site 4,531.
The instruction, program, timing and exteriors are identical.

| Tick | Initial Y=22 | Initial Y=23 |
|---:|:---|:---|
| 0 | check0 (0,22) | check0 (0,23) |
| 1,040 | first3 (0,11) | second3 (0,11) |
| 1,041 | dec3 (0,11) | dec1 (0,11) |
| 1,430 | check0 (0,8) | check0 (0,10) |
| 1,950 | first0 (0,4) | first1 (0,5) |
| 2,340 | check0 (0,4) | check0 (0,5) |
| 2,600 | first2 (0,2) | second2 (0,2) |
| 2,602 | check0 (0,1) | check0 (0,3) |
| 2,991 | stop | sink |
| 9,806 | detector fires | silent |

At tick 1,040 the actual tested amounts are **identical**. Site 4,051
is the bit distinguishing the two successful X-zero tests. Flipping
just this site in the first orbit at this tick changes the upcoming
decrements from three to one. This writes Y=10 instead of 8, changes
every subsequent positive-round entry and suppresses detection forever.
The two ordinary runs require no edits.

```sh
lake build Rule30.DoubleRelayRadix
python3 -m research double_relay_radix 22
python3 -m research double_relay_radix 23
python3 -m research double_relay_radix 22 --edit 0
python3 -m research double_relay_radix 23 --edit 1
python3 -m unittest discover -s tests -p test_double_relay_radix.py
```

## The arithmetic machine

Choose a function H(v,r) in {0,1,2,3} and four final acceptance bits.
The CLI orders `--write` by v then r, eight digits in all.
The construction covers all 4⁸ tables, every subset of accepting
digits and every initial Y≥4. At each visit write Y=4w+2h+r,
with h,r bits.

1. Test whether there are four Y units. If a zero test succeeds
   after j<4 positive tests, take the terminal exit for digit j.
   Otherwise credit those four units to X. Continue transferring
   Y into X one unit at a time.
2. Decrement X in pairs, incrementing Y after each complete pair.
   Count completed pairs modulo four in the instruction label v.
   When X becomes empty, `first` detects an even amount and `second`
   detects an odd one. The tested Y is the full quotient 2w+h,
   its low digit v is 2(w mod 2)+h and the empty exit gives r.
3. Perform exactly |H(v,r)−v| increments or decrements on Y in
   the appropriate direction. Return to `check0` with
   (X,Y)=(0,4⌊w/2⌋+H(v,r)). In particular no correction is performed
   if H(v,r)=v.

For the default `spin` table the two bits of H are
(r,(w mod 2) XOR h). Thus the old low bit becomes the new high
bit and the old high bit contributes to the next low bit.
A change to just the low bit propagates through all later register
values. Their absolute differences at the common entry alternate
1, 2, 1, 2. At the empty tests their quotients differ by 0, 1, 0, 1.
The default terminal rule accepts digits 1 and 2. The two outcomes
are always opposite.

## Physical implementation and scope

[RelayDigit](../digit/README.md) supplies the finite installation,
eight-cell packet, guard and three timing markers. At each entry
the two low register bits are the complement of packet cell 6 and
the literal value of cell 7. Within a positive round, the transfer
of the whole amount to X is complete at tick 130w+2(2h+r). At
tick 130(w+1+⌊w/2⌋), cell 7 at the new center is the raw empty-test
bit r. The next three 130-tick maps compute the new digit for all
four possible incoming digits. After 390 ticks the digit is the
physical input for the next positive round. For the last round
the remaining one to three units, if present, are tested within
that interval. The packet at its end then supplies the final zero-test
label. A single all-time detector reads sites −64 through 72.

The [observer](../../../Rule30/DoubleRelayRadixRead.lean) recovers labels and
both counters from a current row covering the rightmost marker.
It receives no table, original amount, external clock or earlier
label. During correction it reads the old and new digits from
forward cones of at most 389 ticks and follows at most 16 local
steps. The unchanging higher part of the register is recovered
from the geometric schedule. This implementation has genuine
feedback on the two low bits. Each round still discards one bit of
the higher part, so this is a decidable family with a fixed bound
on the number of mutable digits.

* [Path](../../../Rule30/DoubleRelayRadixPath.lean) and
  [table](../../../Rule30/DoubleRelayRadixTable.lean) check every ordinary
  instruction. [correct](../../../Rule30/DoubleRelayRadixView.lean) proves
  the simulation and stationary halting equivalence, with at most
  390 ticks per instruction.
* [round, oneSite and Active.reverse](../../../Rule30/DoubleRelayRadixRound.lean)
  give the physical test, returned amount, single-cell input and
  late intervention after reaching a digit 2 or 3. This is exactly
  the range of `--edit`. The printed decision records the pre-edit
  test and the actual later replacement.
* [Dual.later, Dual.amounts, switch and reverse](../../../Rule30/DoubleRelayRadix.lean)
  prove propagation through arbitrarily many rounds and opposite
  detector behavior on the same deadline.

The replay follows a single Rule 30 light cone. Tests check all
eight table addresses to each destination, 30 complete traces
against an independent instruction interpreter, sampled current rows,
and edits at two different rounds.
