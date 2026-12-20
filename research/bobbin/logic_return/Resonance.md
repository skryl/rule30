# One input sets the clock and supplies an operand

Use two independently chosen nonnegative integers x and N. Install the
following ordinary five-appendant binary word, with no clock script.

```text
(01000)^x   00100   (00010 00100)^N   0000
```

Each 1 is read at its absolute position modulo five. The sequence of
high positions is therefore `1^x 2 (32)^N`. The trailing zeros put the
next write at position 4. A sweep consumes all bits present at its
start. The following table gives the bit at the front of the actual
binary queue after a stated number of sweeps, with all arithmetic in
the final column modulo five. Both x and z are unrestricted.

| N | Idle sweeps | Read after sweep | Front bit is high iff |
|---|---:|---:|---|
| 5z + 2 | 0 | 4 | x + z + 3 = 0 |
| 25z + 10 | 1 | 5 | x + 1 = 0 |
| 125z + 100 | 4 | 8 | x + 2z = 0 |

[Input](../../../Rule30/BobbinLogicTailResonanceInput.lean) checks all
three families in Lean. The binary [replay](bobbin_logic_return_tail_resonance.py)
executes the unmodified appendants. For x = 3 and N = 225, z = 1
in the third row. Sweep 8 ends after 9,673 commands with a high at
the front. With x = 4 and the same N the front bit is low there.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance 3 225
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance.py
```

## A write that affects the next command

At write position 4 each high at residue 1 rewrites as 1. The nearby
marker follows the cycle `2 → 0 → 4 → 12`, adding a fresh 1 every
third sweep. During each idle sweep the independent data at the right
restores write position 4 too. Each 3 in those data advances the
cursor by one. At the first change, an advance of two puts it at 1.
This causes the accumulated 1s to turn into 3s. On the next sweep all
those 3s disappear, shifting the write cursor by the stored count
modulo five before the next marker writes. One more sweep makes the
result a front bit. This is the mechanism in
[Hold](../../../Rule30/BobbinLogicTailResonanceHold.lean) and
[Feedback](../../../Rule30/BobbinLogicTailResonanceFeedback.lean).

[Add](../../../Rule30/BobbinLogicTailResonanceAdd.lean) handles any
suffix C repeated 5z + r times. Suppose one C preserves the cursor for
t sweeps. Let d be its next advance, and g the length of its next high
output modulo five. When r·d = 2, this circuit reads x + gz plus a
fixed offset. The factor g appears because a group of five copies
covers all five cyclic translations of that output. Exactly one copy
of each position becomes a 3. The offset includes the marker, the
number of additions during the wait and the remaining r copies.

## An unbounded lower bound on the waiting time

[Resonance](../../../Rule30/BobbinLogicTailResonance.lean) proves
that 25 copies of **any** word preserve an arbitrary three-position
cursor history. In groups of five the first sweep is automatically
neutral. A nonzero advance from one copy makes the combined output
balanced over the five residues. Its 3s and 4s occur equally often,
so its next output length is divisible by five. A zero advance from
one copy instead leaves five identical output words. Either route
ensures three neutral sweeps for 25 copies.

[Order](../../../Rule30/BobbinLogicTailResonanceOrder.lean) iterates
this argument. If N is divisible by 5^k, the first floor(3k/2)
sweeps cannot change the clock. For N = 5^k and k from 0 through 8,
direct replay gave 0, 1, 4, 5, 7, 8, 11, 12 and 14 idle sweeps.
Whether a change must eventually occur for **every** k is open.

These are source computations. The command dates vary with the
input. Reading at a sweep boundary still requires knowing when the
sweep ends. The front bit is consumed by the source, and no fixed
physical Rule 30 halt alarm or indefinitely reusable control loop is
established here.

## One bit selects a full continuation

A second construction uses [the two elapsed-time responses](../../../Rule30/BobbinLogicReturnSubstRampFire.lean)
as the program. Give it any two desired high-position words. Install
a common program followed by a five-cell slot, then a common terminal
word. The slot is `00000` or `00010`. The entire binary inputs have
the same length and differ at just that one bit.

| Slot | Entering cursors | Sweeps | Final high positions |
|---|---|---:|---|
| 00000 | 43304110 | 8 | First chosen word |
| 00010 | 44443304110 | 11 | Second chosen word |

[Launch](../../../Rule30/BobbinLogicTailResonanceLaunch.lean) proves that
the terminating 0 is the new write cursor in either case, the terminal
and unselected program have disappeared, and all later sweep states
are those of the chosen continuation. For example, both programs
below use exactly 8,734 input bits. The first takes 42,135 source
commands and the second 76,100.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_launch 0 213 0011
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_launch 1 213 0011
```

[Replay](../../../Rule30/BobbinLogicTailResonanceReplay.lean) takes two
arbitrary original **binary tapes**. One more sweep loads all chosen
high positions and their correct write cursor. After the next sweep
the literal binary queue and command phase agree, command for command,
with the selected original program starting at its own first sweep
boundary. The source exhausts exactly when that program exhausts.

## Return a separately stored register

[Memory](../../../Rule30/BobbinLogicTailResonanceMemory.lean) changes the
terminal. An arbitrary run of n literal `00100` slots goes between its
two fixed parts. With either selector bit, all n high residues of type
2 return immediately after the selected word. No part of the program
depends on n. Both paths have the same input position for each cell of
the run. They finish with different cursors, 4 and 1. A selected
continuation may use one more sweep to set a new cursor q and replace
each returned 2 by q+1 modulo five.

[Handoff](../../../Rule30/BobbinLogicTailResonanceHandoff.lean) shows how
to keep all n slots, insert d more, and write a fresh selector for a
second call. The two branches may choose the increment, next bit and
both next program words separately. No reset occurs between the calls.
A fixed prefix of the next binary sweep has already passed when the
second call begins. The proof locates that point on the original orbit.

In the [binary test](../../../tests/python/bobbin/test_bobbin_logic_return_tail_resonance_launch.py)
both inputs start at n = 3. The first branch adds 2 and selects the
second arm of its next program. After 96,572,275 commands it has
emitted `2` and retained five more 2s. The other branch adds 5 and
chooses its next first arm. After 176,701,645 commands it has emitted
`4` and retained eight 2s. All clocks, output programs and the
selector for the second call are generated by the binary source.

The second program was encoded in the first program at initialization.
Repeatedly restoring an arbitrary program without unfolding future
calls is still open. These proofs concern the five-appendant source.
They do not turn the changing source front into a fixed-site Rule 30
detector.

## Compute the selector from a live operand

The second selector need no longer be written as part of the program.
[Branch](../../../Rule30/BobbinLogicTailResonanceBranch.lean) uses
the retained run `2^N` itself. Give that run write position 2, and
the next sweep makes it `3^N`. The caller can add d more 3s. On
the following sweep they vanish, advancing the cursor by N+d modulo
five. Residues 0 and 1 choose the two supported durations. This read
consumes the run.

[Port](../../../Rule30/BobbinLogicTailResonancePort.lean) inserts a
programmable word between two raw registers. Each digit of that word
has a fixed representation. Under one selector the representation
writes the requested digit. Under the other it disappears. Either way
both registers are still present after the first call.

[Choice](../../../Rule30/BobbinLogicTailResonanceChoice.lean) gives the
selector two functions. On 1 the registers concatenate to give N+M.
On 0 a word between the registers causes the second register to receive
cursor 1 while the first receives 2. The first register therefore
becomes the new selector while the second keeps all M of its highs.
After the new branch, the selected word is followed by those M highs.

| Bit | N | M | Newly computed selector | Resulting high positions |
|---|---:|---:|---|---|
| 0 | 5 | 3 | 0 | 0 2 2 2 |
| 0 | 6 | 3 | 1 | 4 2 2 2 |
| 1 | 6 | 3 | Unused | Nine 2s |

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_choice 0 6 3
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance_choice.py
```

[Table](../../../Rule30/BobbinLogicTailResonanceTable.lean) then consumes
M as well. The first result i chooses the offset e used in the second
test. The indices are i = (N+d) modulo five and j = (M+e(i)) modulo
five. Provided each is 0 or 1, the source exhausts exactly when the
selected one of four arbitrary binary programs exhausts. Both branch
choices happen in the original run.

There is a substantial size cost. For target words empty, `1`, `11`
and `111` and zero offsets, the [shared binary replay](bobbin_logic_return_tail_resonance_choice.py)
uses a compressed representation of 101,829,911,859 input bits at
N = M = 5. It performs the equivalent of 538,993,505,510 cyclic
commands through the selected program's first sweep. Repeated equal
substrings share work. The runner uses the observed cursor to identify
the reporting date. It never inserts a bit, selects the actual program
or changes an appendant. This proves two consecutive computed reads.
It still consumes a separately installed instruction for each.

## Read a digit and rewrite the rest of the same register

[Quotient](../../../Rule30/BobbinLogicTailResonanceQuotient.lean)
encodes a count N with N copies of the high-position word `300000`.
Each copy occupies 30 binary cells. When N = 5n+b and b is 0 or 1,
the count itself supplies the timing that selects one of two arbitrary
output words. This time there is no separate selector bit. At the
branch, each block of five copies becomes one of two intermediate
words, depending on the timing. The last b copies leave no output.
[QuotientRun](../../../Rule30/BobbinLogicTailResonanceQuotientRun.lean)
converts the intermediate words back to n copies of `2`.

| N | Selected word | Retained highs | Sweeps | Binary commands |
|---:|---|---|---:|---:|
| 5 | 021 | 2 | 37 | 81,204,223 |
| 16 | 340 | 222 | 36 | 147,295,193 |

The fixed parts of this example occupy 15,386,829 bits. Only the number
of 30-bit units varies. The [binary replay](bobbin_logic_return_tail_resonance_quotient.py)
observes the phase after the first sweep to determine the reporting
date. Neither that observation nor the arithmetic specification feeds
back into the tape.

[QuotientCycle](../../../Rule30/BobbinLogicTailResonanceQuotientCycle.lean)
moves the rear timer to the front and uses
[RebaseScale](../../../Rule30/BobbinLogicReturnRebaseScale.lean) to
rewrite the register. On each supported branch the programmer chooses

* an integer multiplier m from 1 through 6,
* any nonnegative offset d and any successor control word, or
* a terminal operation that erases the remaining register and
  dispatches an arbitrary source state.

The live case writes m·n+d copies of the original unit, up to equality
after one more sweep. For example, `223000` and `300000` have exactly the
same offspring and outgoing phase at every incoming phase. This
permits the next instruction to process the changed count. The current
constructor consumes its own control word. Iterating it without a
precompiled tree needs reusable control. These are statements about
the five-rule source and its exhaustion. A physical Rule 30 halt result
also needs a compatible initialization and detector theorem.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient 16
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance_quotient.py
```

## A common instruction clock

[Clock](../../../Rule30/BobbinLogicTailResonanceQuotientClock.lean)
pads the retained highs with phase 1, fixing the instruction period at
87 sweeps for both arms, all six multipliers and erase. Sweep widths
still vary with the data. In [Program](../../../Rule30/BobbinLogicTailResonanceQuotientProgram.lean)
the same program can run on any supported input to the chosen unfolding
depth. A trace of k instructions yields the state after 1+87k sweeps,
including the one sweep needed for equivalent register encodings to
converge.

The [two-step example](../../../Rule30/BobbinLogicTailResonanceQuotientAnd.lean)
starts with N = 25n+5b+a, where a,b are bits. The first branch chooses
the multiplier 5 when a is zero and 6 otherwise. After division by
five, multiplying by 5 forces the next low digit to zero and
multiplying by 6 preserves b. The second site reads the rewritten
digit. The binary queue exhausts exactly when both bits are one.
All four cases use the same program and 175 sweeps with no cursor
observation.

| N | Rewritten count | Final high positions | Binary commands |
|---:|---:|---|---:|
| 25 | 25 | 0 | 709,478,676,991,250 |
| 26 | 30 | 0 | 1,317,166,882,998,300 |
| 30 | 30 | 0 | 709,478,677,002,120 |
| 31 | 36 | Empty | 1,317,172,439,594,895 |

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient 31 --and-gate
```

This example costs 133,754,488,403,620 bits before adding the register.
A concatenation DAG lets the replay share repeated substrings.

[Renew](../../../Rule30/BobbinLogicTailResonanceQuotientRenew.lean)
also gives a finite test for a reusable program. In place of the
finite-tree encoder, choose a controller word for each label. The two
arms must traverse the prescribed phase sequences, returning the
destination controller and offset after one sweep of normalization.
The required histories for a test depend only on the arm and the
coefficient. The test quantifies over no unbounded register.
[Infinite](../../../Rule30/BobbinLogicTailResonanceQuotientInfinite.lean)
proves that if these tests hold, an infinite legal trajectory never
exhausts the source. We have no nontrivial closed controller family
passing the tests so far.

## Two returns of a small controller

The [370-bit example](../../../Rule30/BobbinLogicTailResonanceQuotientTwice.lean)
uses a different unit. Each digit is the position of the high bit in
a five-bit slot, indexed from zero. The initial high positions are
`3330330333` followed by eight copies of `33303333`. The first sweep
normalizes the layout. The table records exact boundaries on one
binary run.

| Sweeps | Binary commands | Bits left | Cursor | Controller | Population |
|---:|---:|---:|---:|---|---|
| 1 | 370 | 114 | 4 | 30 | 13024130 |
| 7 | 623 | 21 | 4 | 30 | 130 |
| 13 | 698 | 10 | 3 | 30 | Empty |

[Origin](../../../Rule30/BobbinLogicTailResonanceQuotientOrigin.lean)
tracks which high positions supplied the next controller. During the
first six-sweep step the old `30` supplies `3` and the data supply
`0130`. During the second the old `30` disappears. The three remaining
data positions supply the entire new `30`. From then on this example
gains one high every three sweeps and never exhausts.

Those steps agree with the formula 5n+3 → 3n for n equal to 1 and 0.
The next test fails. Starting with 13 units, the source never visits
the normalized six-unit state. At command 1,398 only two zero bits
remain and at command 1,400 the queue is empty. All these claims refer
to the five-rule source.

[Shrink](../../../Rule30/BobbinLogicTailResonanceQuotientShrink.lean)
reduces an arbitrary fixed controller and unit pair with an update
5n+r → mn+d, where m is positive and 0 ≤ d < r, to three necessary
tests. Absorb d units into the fixed prefix. At n=0 the missing
suffix gives r−d repetitions of the translated unit profile. The
n=1 result fixes m and the n=2 result must agree. The
[native scan](tail_quotient_shrink.cpp) included all 12,207,025
nonempty normalized starting states for n=0 with at most nine highs.
Each input could use its own return time from 1 to 87 sweeps.
Six matches survived the first two tests, none survived the third.
The search is bounded, and the Lean proof covers the reduction to
the tests. It does not certify the native enumeration.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_twice 8
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_twice 13
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance_twice.py
g++ -O3 -std=c++17 -march=native research/bobbin/logic_return/tail_quotient_shrink.cpp -o /tmp/shrink
/tmp/shrink 9 87
```

## Let reconstructed control steer data

The [pilot](../../../Rule30/BobbinLogicTailResonanceQuotientPilot.lean)
adds an arbitrary word before the same controller. Each letter is
encoded separately using [four packets](../../../Rule30/BobbinLogicTailResonanceQuotientPulse.lean).
With three units, the controller processes the payload in one pass.
With eight, after the first six-sweep pass there is still a live
payload ahead of the reconstructed controller and three units.
The second pass acts on that payload again. Two final sweeps deliver
the new high positions and the requested cursor.

For example, encode `abba` once, with the following substitutions.

| Starting units | Image of a | Image of b | Result | Cursor | Total sweeps |
|---:|---|---|---|---:|---:|
| 3 | 02 | 1 | 021102 | 2 | 9 |
| 8 | 4 | 30 | 430304 | 1 | 15 |

Both inputs have an identical 1,312,980-bit prefix. Only the shared
unit's repetition count differs. The substitutions can be arbitrary
finite words of high positions, including empty words. This gives
one conditional rewrite of an unbounded payload. It still consumes
the encoded input. The controller here has no demonstrated reset
for a third pass.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_pilot abba
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance_pilot.py
```

## Switch the reconstructed controller with individual input bits

[Pins](../../../Rule30/BobbinLogicTailResonanceQuotientPins.lean)
uses one five-bit slot `0b000` per bit before the same 370-bit program.
Changing a bit changes exactly one source cell. If n bits are set, then
after sweep 1 the highs are n copies of `2` followed by `3013024130`.
After sweep 7 they are n copies of `3` followed by `30130`. These
new 3s move the cursor on sweep 8, so the reconstructed control acts at
phase 4+n modulo 5. The five-rule source exhausts exactly when n modulo
5 is 1, 3 or 4. For 0 and 2 it reaches a nonempty phase-4 word that
can never lose its last high. This is an exact source exhaustion test.
It does not by itself give a physical Rule 30 alarm for these slots.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_twice --pins 101101
```

## Turn the controller itself into stored data

[SeedLoad](../../../Rule30/BobbinLogicTailResonanceQuotientSeedLoad.lean)
takes a word of independent `0000b` slots. The two surrounding program
words depend only on the two requested continuations. Let N be the
number of set bits. The arithmetic guarantee applies when N = 5n+b
with b equal to zero or one.

At sweep 11 every set bit has become a block `223000`. The previous
eight-unit pilot has generated `30130` at the end, with nothing after
it. [Seed](../../../Rule30/BobbinLogicTailResonanceQuotientSeed.lean)
tracks those last five highs separately. Each complete group of five
blocks yields one register high `2`. The remaining b blocks change the
phases that the controller sees.

| b | Descendants of 30130 after selection | Final contribution | Final sweep | Cursor |
|---:|---|---|---:|---:|
| 0 | 3 | empty | 48 | 3 |
| 1 | 131 | 2 | 47 | 2 |

The queue now carries the chosen continuation followed by n+b copies
of `2`. The extra high on the second branch is a descendant of the
old controller. For the continuations `021` and `340`, changing the
final input bit from `111110` to `111111` changes the resulting high
positions from `0212` to `34022`. The two initial source words both
contain 276,348,450 bits. The replay shares repeated substrings and
reads the live phase at sweep 12 to choose when to print the result.
This gives the next operation a register of unbounded size. Restoring
control for an unbounded sequence of operations remains open.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance_seed 111111
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance_seed.py
```

## Three cursor updates from one repeated word

[Spindle](../../../Rule30/BobbinLogicTailSpindle.lean) takes a different
approach. The source has one repeated unit, ending partway into the next
copy. There is no separate program. Each digit here names the position
of the only high bit in a five-bit slot. The initial cursor is 2.

| Factor k | Repeated unit | Final partial copy | First register after | Next register after |
|---:|---|---|---:|---:|
| 2 | 0031140001 | 0031 | 8 sweeps | 9 sweeps |
| 3 | 000100311133333313333 | 00010031113333 | 7 sweeps | 8 sweeps |

With N complete units the first cursor after a sweep is N−k modulo
five. Consider the branch N = 5m+k. The first register has m complete
units. Write m = 5j+a with a a base-five digit. The next register
contains k·j copies of a new word, followed by part of the same
repetition. Its cursor is 3a+k−3 modulo five. The very next sweep reads
j modulo five. All 25 ordered pairs of these last two cursor values
occur. No intervention chooses the later input or the phases.

Using the short repeating word as the new unit, the three
count-dependent sweeps have masses 10, 4, 10 on the first
route and 10, 3, 5 on the second. Mass counts the highs emitted by a
single complete unit at that step. Lean groups the last units in
batches of k for the cursor calculation. Both routes start above the mass
limit in the [two-event bound](Cut.md). These are finite trajectories.
The later units have no demonstrated route back to the first one.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_spindle 2 67
python -m research.bobbin.logic_return.bobbin_logic_return_tail_spindle 3 68
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_spindle.py
```
