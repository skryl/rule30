# Checking a two-counter simulation at nine pairs of inputs

An ordinary finite table can give the two live labels **different
arithmetic instructions**. A certificate specifies a representation
at each phase of a repeated sequence. The checker needs just the nine
pairs in `{0,1,2}²` per phase and live label, even for unbounded
initial values. [The grid theorem](../../../Rule30/TwoAffineGrid.lean) proves why
the test is sufficient. [The simulation](../../../Rule30/TwoAffineSim.lean)
turns a passing certificate into `Two.Realizes`.

## A 13-label example

[Choice.valid](../../../Rule30/TwoAffineChoice.lean) checks this program by
kernel reduction. A DEC instruction takes the first destination after
decrementing and the second on zero. Label 12 halts.

| Phase | Trit 0 | Trit 1 | Y at entry, by trit |
|---|---|---|---|
| 0 | 0. INC Y → 2 | 1. INC Y → 3 | B, B |
| 1 | 2. INC Y → 4 | 3. DEC Y → 5, 5 | B+1, B+1 |
| 2 | 4. DEC Y → 6, 6 | 5. DEC Y → 12, 7 | B+2, B |
| 3 | 6. DEC Y → 8, 8 | 7. DEC Y → 9, 9 | B+1, B with B=0 |
| 4 | 8. DEC Y → 10, 10 | 9. DEC Y → 10, 11 | B, B |
| 5 | 10. DEC X → 0, 1 | 11. DEC X → 0, 0 | B, B |

X equals the first bank A throughout. Decrement A at phase 5 and
the second bank B at phase 4, saturating at zero. The independent
bank streams leave the instruction at phase 1 undecided. From
the same Y = B+1, one live label increments and the other decrements.
On the next instruction the latter path halts if B is positive.
Its surviving path into label 7 guarantees B=0. The grid checks
both the use and the establishment of this guard.

`Choice.realizes` covers **every** starting pair of naturals in either
label. `Choice.switch` clears only physical site −2 of the label 1
input and enters label 0 with both original amounts. There are no
further interventions.

[Choice.dates](../../../Rule30/TwoAffineChoiceTime.lean) gives the exact
first hit. With trit 1 the detector first fires at tick 27876 if
Y > 0. With the one-site edit the first hit is at
55752(X+1)+27876 if Y > X+1. Each orbit stays silent forever if
its respective inequality fails. Thus for every 1 ≤ Y ≤ X+1
one physical cell changes a halt into permanent silence.

To see why, a trit-0 pass takes six instructions, decreases both
amounts with saturation and selects trit 1 precisely if X was zero
on entry. A trit-1 pass takes three instructions to reach halt when
Y is positive. At Y=0 it takes six to return to trit 0 with Y=0.

## What the certificate says

Each phase specifies the following finite data.

* Two readouts mapping the bank pair A,B to the source configuration.
  Each has a fixed source label. Each counter is a form c+aA+bB,
  with arbitrary natural coefficients.
* A guard on the live label and positivity of the two banks.
* Two independent updates. Each maps zero to u and n+1 to u+j+rn,
  for arbitrary natural u,j,r. This includes hold, increment,
  saturating decrement, reset and multiplication by a constant.
* Eight next trits, indexed by the live label and the two bank flags.
  Trit 2 means halt.

The test starts in each enabled representation, requires a live source
instruction, and executes one ordinary step. A proposed halt must lead
to a halt instruction. Otherwise the next representation must be
enabled and reproduce **the entire** new configuration, including the
program counter and both counter amounts.

Fix B and vary A along 1,2,3,… . Every pre-step form has constant
zero status. The source therefore takes one fixed instruction exit.
Its two resulting amounts and the candidate next representation have
the form f(n) = f(0)+sn for n = A−1. Agreement at n=0,1 fixes the
intercept and slope. The two updated banks are also of that form.
Their zero predicates may change between n=0 and n=1 but are constant
from n=1 onwards. Thus the next guard is checked everywhere too.
The test at A=0 covers the detached zero case. Repeat the argument
along B. This proves `Valid.all` on every natural pair.

## Inferring the dispatch and the largest guard

Given the readouts and updates, [Search.plan](../../../Rule30/TwoAffineSearch.lean)
discards any supplied guard and dispatch. Start with all 8D combinations
of phase, live trit and bank flags. For each combination try all three
exits. An exit must work on every grid point with these flags and lead
either to a genuine halt or to a surviving combination with exactly the
required configuration. Remove combinations that have no exit and repeat
until stable. Every changing pass removes at least one combination.
Choose the first surviving exit for each remaining combination.

[Search.admitted](../../../Rule30/TwoAffineMax.lean) characterizes the result.
A starting point is enabled exactly if **some** valid guard and
dispatch on the same readouts and updates admits it. Every valid
guard survives each deletion by induction. At convergence the choices
pass the grid, so one plan admits all such points together.
An empty guard is possible. The compiler checks the requested entry.

[The Python implementation](two_affine.py) uses the ordinary interpreter
from `double_live_grid.py`. On the example it recovers the Lean
dispatch and disables exactly the two cases at phase 3 with trit 1
and B positive, regardless of A. The inference and the check run before
the input is installed.

## Finding the layout from the program

[The search](../counter/two_affine_find.py) takes a program, a period and one or two
entry labels. It requires direct entry with A = X and B = Y at each
requested label. At every other phase it chooses both labels, all
nonnegative coefficients without an upper bound, the two bank
operations, the guards and the dispatch. Available operations are hold,
saturating decrement and increment. The Python API also accepts other
finite menus of updates.

Each grid point is concrete. A finite set of cases for each bank
operation reduces all the equations to linear integer arithmetic.
After Z3 supplies labels, frames and updates, the program discards
the proposed routing, infers the largest guard and rechecks every
transition. The optional Lean output contains the program itself,
a certificate checked by kernel reduction and a halting equivalence
for **all** natural operands at each entry. No solver result or
timeout is used as a proof.

```sh
lake build Rule30.TwoAffineSim
python3 -m research two_affine_find 6 --lean > /tmp/Found.lean
lake env lean /tmp/Found.lean
python3 -m research two_affine_find 1 --program '[["decY",0,1],["halt"]]' --entry 0
```

Labels are indices starting at zero. An increment takes one destination,
a decrement takes its positive and zero destinations, and halt takes none.
With no program argument the search uses the 13-label example and both
entries. Failure is specific to the period, entry convention and update
menu. An inconclusive solver run is reported separately.

## Exactly which periods work

[Choice.periods](../../../Rule30/TwoAffinePeriod.lean) proves that the example
admits a layout of positive period D **if and only if 6 divides D**.
For necessity, even a separate choice of initial trit and bank values
for every input at label 0 with Y = 0 cannot help.

At phase zero the two live trits must represent labels 0 and 1. The
first is required at entry. Starting with X = D−1 gives the second
after 6D steps. Now start with X = floor(D/6). After D steps the
program is at label 2(D mod 6), again in phase zero. The only even
label available there is 0. Conversely, repeating the six-phase
certificate works at every multiple of six by `Valid.tile_of`.
This lower bound allows **all** updates of the stated monotone form.

## A faster installation

[The eleven-command compiler](../../double_tape/three_short/README.md) accepts
the same certificates. It keeps the 427-site detector, changes the
duration per instruction to 4,444 ticks and needs just 16,662+45,551N
patch sites. To use it with a synthesized proof, add `--short` to
`two_affine_find.py --lean`. The original three-map compiler and its
timings follow below.

## The physical contract and the restriction

Let D be the number of phases and N = (max(A,B)+3)D. Each bank
update is order preserving. The [recurrence proof](../../../Rule30/DoubleTapeThreeStable.lean)
makes both flags periodic after (max(A,B)+1)D instructions.
With two continuing trits, a first halt must occur by N.

The encoder loads the [stationary controller](../../double_tape/three_pair/README.md)
with a sequence of independent flag reads in A,B,A order. It uses
16662+95243N sites between a common period-101 tail and a blank tail.
The detector occupies sites −407 through 19. [Rel.by_tick](../../../Rule30/TwoAffineTime.lean)
says that a hit has occurred by **any** tick t exactly when the ordinary
machine is stopped after floor(t/9292) instructions.

The bank updates are independent of the live trit. It can change the
decoded amounts and their use in later instructions, but its actions
must admit this periodic representation. The finite bound rules out
using this certificate family alone to simulate arbitrary two-counter
programs. The physical controller does not store two growing binary
registers. The amounts are recovered from the phase, trit and banks
in the simulation relation.

```sh
lake build Rule30.TwoAffinePeriod Rule30.TwoAffineMax
make preload_fast
python3 -m unittest tests.python.two.test_two_affine tests.python.two.test_two_affine_find
python3 -m research two_affine 0 1 --replay
```

The replay builds 2,302,494 input sites, checks the 427-cell pattern
at every tick through shutdown and samples 25 instruction boundaries.
The original row first fires at 27876. Clearing site −2 produces no
match. The proof extends the finite observation to the infinite future.
