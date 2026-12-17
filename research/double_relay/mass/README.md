# One physical bit changes an unbounded payment

The [two-counter controller](../../../Rule30/DoubleRelayMassProgram.lean)
uses the same Rule 30 installation as [the rotating digit](../radix/README.md).
In this program the low bit chooses **how many unit increments to make
for every remaining group**. A one-site reversal at a Y-empty test
leaves the two tested amounts intact. After `j` completed groups
the two Y values differ by `8j+2`.

## Example

```
python3 -m research double_relay_mass 62 --all
python3 -m research double_relay_mass 62 --edit 0 --all
python3 -m research double_relay_mass 63
python3 -m research double_relay_mass 65
python3 -m unittest discover -s tests -p test_double_relay_mass.py
lake build Rule30.DoubleRelayMass
```

Inputs 62 and 63 differ at site 4531 alone. With input 62, toggling
site 4231 at tick 650 produces the entire subsequent instruction
trace of 63. This table records the signal after that change.
The replay records the instruction immediately before it.

| Tick | Event | Original (X,Y) | Edited (X,Y) |
|---:|---|---:|---:|
| 0 | check0 | (0,62) | (0,62) |
| 650 | Y zero, signal 0 or 1 | (31,0) | (31,0) |
| 780 | Initial credit | (24,0) | (24,2) |
| 910 | First group | (12,4) | (12,14) |
| 1040 | Second group | (0,8) | (0,26) |
| 1430 | check0 | (0,8) | (0,26) |
| 1690 | Y zero | (4,0) | (13,0) |
| 2340 | check0 | (0,4) | (0,5) |
| 2991 | stop or sink | (0,0) | (0,0) |

The fixed detector fires at tick 9806 on the original run.
It remains silent forever after the switch. The unedited run
uses no interventions. A switch is a counterfactual test of
the signal's effect.

## Program

Write the input as `Y=S(h)*w+2h+r`, with bits h,r, positive w and
`S(0)=4`, `S(1)=12`. This is a restricted input domain. For example
6 and 7 are excluded. Start with X empty at instruction `check0`.

1. Try four unit decrements of Y. Running out early accepts one
   or two and rejects zero or three. Otherwise credit X twice
   and continue turning pairs of Y into units of X. The finite
   control records X modulo four and the parity r of Y consumed.
2. At Y zero, X is `S(h)*w/2+h`. Its residue is `2b+h` for
   `b=w mod 2`. The physical bit at site 7 is r. Remove
   `b*S(h)/2+h` from X and deposit the new digit
   `a'=2r+(b XOR h)` in Y.
3. For each of the remaining `floor(w/2)` groups, debit X by
   `S(h)` and credit Y by `S(r)`. These are sequences of
   ordinary unit instructions. After every group, the complement
   of site 6 in the moving packet gives h and site 7 gives r.
   With X empty, return to **the same check0 instruction** with
   `Y=S(r)*floor(w/2)+a'`.

Each positive pass takes `130*(w+4+floor(w/2))` Rule 30 ticks.
The Y-zero test occurs at tick `130*w` relative to that entry.
Group j is visible `130*(j+1)` ticks after the test, starting
with j=0. The single-row reader recovers each source instruction
using the three geometric markers and at most 129 ticks of local
evolution. Each source step costs between 1 and 390 ticks.

## What is proved

* [Paths](../../../Rule30/DoubleRelayMassPath.lean) and
  [the phase table](../../../Rule30/DoubleRelayMassTable.lean) verify
  all unit steps. [correct](../../../Rule30/DoubleRelayMassView.lean)
  proves halting equivalence. [exact](../../../Rule30/DoubleRelayMassRead.lean)
  and [exactEdited](../../../Rule30/DoubleRelayMassEdit.lean) verify
  the reader on both the original and changed runs through the
  final instruction. At the first test an edit on either digit
  2 or 3 yields the alternate reading at every remaining tick.
* [Branch.rates](../../../Rule30/DoubleRelayMassRound.lean) checks each
  packet during payment. [switch, Split.test, Split.groups,
  Split.next, Split.later and Split.pulse](../../../Rule30/DoubleRelayMass.lean)
  cover an intervention at any reachable test with h=1. The
  next whole quotient is paid at the other rate. On successive
  positive returns with normalized amount u, the difference in Y
  alternates between `8u+2` and 1. The alarm result reverses on
  the same deadline.
* [repeated](../../../Rule30/DoubleRelayMass.lean) proves arbitrarily many
  strict increases at check0. With `w=4^n*u`, digit 1 and u
  positive, the program makes n successive two-pass transitions
  of the form `16k+1 → 24k+2 → 4k+1`. Input 65 demonstrates
  `65 → 98 → 17 → 26 → 5` before the terminal pass.

The two counters can be simultaneously arbitrarily large during
payment. Their normalized group count still follows a predetermined
halving schedule, and the physical state outside that schedule has
four possibilities. This proves neither independent unbounded
storage nor universality. The seven replay tests compare 24 full
traces with a separate finite INC/DECJZ program, exercise all four
rate pairs, and check samples of both continuations directly from
their current rows.
