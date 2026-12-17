# A changing carry on the five-rule queue with a fixed alarm

The original five appendants `10000, 00100, 01000, 0, 00110` now
support the following choices on a single Rule 30 installation. The
detector is **01 at sites 0 and 1**, enabled from tick zero. The full
moving queue parses at tick zero and at every later command through
exhaustion. No intervention is needed on the run.

* A finite Boolean test on the control bits selects a generated
  phase-two head. On acceptance it writes X = `01000`, reads that
  entire X back and exhausts the queue. The stationary signal follows.
* On rejection the same command skips. One option runs any finite
  array of two-bit counters indefinitely. Both operands are generated
  and can change. A second option grows arbitrarily wide while
  returning every stored payload bit. Neither option ever signals.
* More generally, the rejecting branch can resume **any** fixed-width
  original-five family proved to survive on the rejected inputs,
  starting with its first generated sweep.

[Weft.complete](../../../Rule30/BobbinWeftResult.lean) gives the common
simulation and alarm equivalence. [Weft.lateCarry](../../../Rule30/BobbinWeftResult.lean)
locates real carry operations arbitrarily far past the last possible
alarm time. This also identifies the missing connection to
universality. The available detector commits to a finite test. The
later operands keep affecting queue writes but cannot reopen it.

## Two calculations in the same physical run

Fix the lengths of the control word x and payload y. A task chooses
a truth table f on x and a fixed number n of Boolean functions on x
and y. The functions produce a word v. All tables can be specified
in advance. [Code](../../../Rule30/BobbinWeftCode.lean) uses the
[synchronized compiler](../../cyclic/scan_bobbin_sync/README.md) to build the
queue from literal input slots. It selects formulae before the actual
bits are inserted. For arbitrary families across lengths, effective
installation requires effectively given tables.

The [board](../../../Rule30/BobbinWeftRig.lean) uses a separate
[Duet](../../copper_guard/duet/README.md) evaluation of f, consisting of one
literal clause per table row, with no payload argument. At fixed x
and payload length the receiver is identical for all y. A silent
multiple-of-five lead gives it room. [Boot](../../../Rule30/BobbinWeftBoot.lean)
moves the origin to the first actual command. All inputs have the
same period-533 west and zero east backgrounds. Different initial
queue tapes can require different time shifts.

The [orbit](../../../Rule30/BobbinWeftOrbit.lean) has a unique full tape and
command parse, plus a unique positive clock increment for each
executed move. [Control](../../../Rule30/BobbinWeftControl.lean) locates the
physical registers, the selected tap, and the later contact carrying
the same complement of f. A diagnostic flip at the selected tap
changes the later sample. A separate flip at the contact suppresses
the signal. These diagnostic trajectories are distinct from the
autonomous simulation.

## Which head controls the detector

The source follows a generated precursor of length 50n+57. Its
descendants appear at a common command J, with J mod 5 = 2. The
[gate](../../../Rule30/BobbinWeftInput.lean) uses B = `00010`, which emits
one zero when entered at phase zero. Its accepting precursor is

```text
10000 B^(10n+10) 00
```

At J the queue consists of one high followed by W−1 lows, where
W = 10n+15. [Return](../../../Rule30/BobbinWeftReturn.lean) gives the exact
sequence.

| Command | Queue before the command | Appendant |
|---|---|---|
| J | 1 followed by W−1 lows | X |
| J+1 | W−1 lows followed by X | empty |
| J+W | X | empty |
| J+W+1 | 1000 | 0 |
| J+W+2 | 0000 | empty |
| J+W+6 | empty for the first time | none |

Put U = rate · 2^J and S = 2^W. The [timing](../../../Rule30/BobbinWeftTiming.lean)
uses offset 3S. On the original board clock the local trigger is at
T = U(9+16S)+2. On acceptance even T+72 precedes the next queue
launch at J+1. The empty launch comes at 320US, strictly before
the report. Subtracting the common start tick on this run preserves
the ordering. The report thus follows exhaustion even though the
choice has already been made.

## Two ways to keep running

### Returned bits and growing storage

Write Y = `00100`, P = `10000` and Z = `00110`. Prepend a high to
v so the empty payload is covered too. In the growing option, two
lows at J lead to phase four. Each round r has lanes of 5(r+2)
cells. Each lane is r copies of Y followed by X Y for one or Y X
for zero. Three full sweeps map X to P, P to Z, Z to Y X, and
leave Y fixed. Hence r increases by one on every round.

On the Z sweep the fourth bit of the first pair member is a real
phase-two test. Its high appends X and its low skips. The next
round returns the same bit at the second cell of the new pair.
[Lane](../../../Rule30/BobbinWeftLane.lean) proves the full queue before and
after each such test, the receipt and the ordered repeat.
[Ray](../../../Rule30/BobbinWeftRay.lean) compares two equal-length payloads
at corresponding commands, which may occur at different physical
times. Opposite bits give an exact rightmost discrepancy at tap
j+1 for command j. This remains the rightmost discrepancy on the
corresponding rays at every equal elapsed time thereafter.
For the identity payload, different words give different initial
physical rows. The number of independently stored bits stays fixed
while the represented queue length grows.

### A surviving program and an actual carry

For the [second option](../../../Rule30/BobbinWeftResume.lean), put an arbitrary
n-bit v into the rejecting precursor

```text
B^(n+3) v 0^(44n+42)
```

At J the queue consists of n+3 lows followed by the first sweep
output of v. After these lows the phase is exactly n mod 5. For
each k ≥ n, the queue at J+3+k is the queue at k from v, with the
same rule phase. [Port](../../../Rule30/BobbinWeftPort.lean) proves that the
negative branch survives exactly when the inserted computation
survives. The premise is essential. The compiler cannot automatically
add a sound detector to an arbitrary computation of unknown outcome.

[Count](../../../Rule30/BobbinWeftCount.lean) instantiates this interface
with the [two-bit incrementer](../../forward_loom_bobbin/counter/README.md).
At every generated sweep the two phase-two commands sample a low
bit b then a high bit a. At the next sweep those operands are NOT b
and a XOR b. Each high physically appends X and each low skips.
The whole array returns after four sweeps, so it provides feedback
but no carry between registers or growing numeric range.

Two checks isolate the carry. [Ripple](../../../Rule30/BobbinWeftRipple.lean)
compares two **unedited** physical inputs that differ in the low
input bit. At every even generated sweep the current high operands
agree. The next high operands differ at the specified raw moving
tap. [Cause](../../../Rule30/BobbinWeftCause.lean) instead changes just the
low cell in the generated binary tape at a sweep boundary, keeping
every other cell and the phase fixed. Every source continuation of
that edited tape has the opposite high operand at the next sweep.
This latter statement is a source intervention. A single physical
cell flip implementing that entire edited tape has not been proved.

## A sharp visible deadline for all GuardDuet boards

[Deadline](../../../Rule30/BobbinWeftDeadline.lean) covers any program,
any controller and any boot tick t up to the scheduled report.
No source witness or nonzero header is required. Let T be the
trigger, F the flight time and L = 4 floor(T/17)+17 the link count.
The report date is D = T+72+129L on the original board clock.

Let R be the last high in the booted row. The board's moving
clock changes at its selected pin. A completely blank region from
the pin eastward could never do this. The pin lies at or east of
−F. Translation to the stationary detector and the rightward
motion of the last high give

```text
R ≥ F+34−T+41L+t
147D+533t < 533R
```

When a report occurs the first one after boot is at D−t. A finite
input presentation with exclusive right endpoint E must have R < E,
even if its periodic padding is unspecified. It therefore suffices
to simulate the finite light cone through floor(533·max(E,0)/147)
ticks. The Boolean procedure uses only the physical encoding and its
input. [Sharp](../../../Rule30/BobbinWeftSharp.lean) shows that no smaller
rational slope in R works uniformly, even with additive slack, by
varying only the independent delay of an accepting board. This
last variation concerns the board's signal. It need not preserve
all the conditions of a particular source simulation.

This rules out a computable reduction of general two-counter
halting to the fixed alarm through this family. The argument leaves
other detector constructions and unrestricted five-rule cyclic tag
halting open.

## Replay

```sh
lake build Rule30.BobbinWeftResult
python3 -m unittest discover -s tests -p test_bobbin_weft.py
python3 -m research bobbin_weft 0110 --control 01
python3 -m research bobbin_weft 0110 --control 00 --meter
```

The Python replay starts at the precursor and separately executes
the physical Duet transition train through its outlet. The immense
startup, complete queue clock and stationary detector are covered
by Lean. For XOR and control `01`, the four-bit growing option
takes 318 commands from the precursor to first empty. For control
`00` and meter payload `0110`, the observed sweep pairs are
`0110 → 1011 → 1100 → 0001 → 0110`, starting at command 1,953,309
from the meter precursor.
