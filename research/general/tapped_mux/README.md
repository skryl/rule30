# A borrow chooses a write, a reread and a later decision

Start the [ruler](../ruler/README.md) with its single changed cell. A two-bit
register decrements when another register is zero. The borrow writes
a high bit. That bit chooses which of two other cells changes. A later
read selects exactly the cell just written and controls a second choice
of destination. Both choices occur on **one unedited orbit**.

Every address below is a fixed moving offset j. At tick t its physical
site is t+j. All the data bits in this example are individual sites,
with no complements or XORs in the register code.

| Role | Sites |
| --- | --- |
| Source X, low bit first | −4, −8 |
| Source Y, low bit first | −6, −10 |
| Upper U, low bit first | −12, −18 |
| Upper V, low bit first | −15, −19 |
| Two destinations D and Z | −18 and −19, the high bits of U and V |
| Read result R | −20 |
| Intermediate Q | −21 |
| Taps 10 and 11 | −22 and −23 |

## Follow both choices

```sh
python3 -m research tapped_mux
python3 -m research tapped_mux --cycle 1
python3 -m research tapped_mux --programs
```

| Event | First path | Second path |
| --- | --- | --- |
| X=0 selects the decrement | Tick 350,340 with Y=0 | Tick 362,628 with Y=2 |
| New pair X,Y | Tick 351,876 gives (3,3) | Tick 364,164 gives (3,1) |
| Selector B, the new Y.high | 1 | 0 |
| Initial upper pair U,V | (3,0) | (3,0) |
| Instruction | 02E | 76D |
| Write to D,Z | Tick 376,452 gives 10 → 00 | Tick 388,740 gives 10 → 11 |
| Reread into R | Tick 376,478 gives 1 | Tick 388,766 gives 0 |
| Write to tap 10 | Tick 376,480 gives 0 → 1 | Tick 388,768 gives 0 → 0 |
| Write to tap 11 | Tick 769,696 gives 1 → 1 | Tick 781,984 gives 0 → 1 |

The paths are interleaved. Every event on the second path occurs
12,288 ticks after the corresponding event on the first. Add 393,216
ticks to see the next pair of instructions. The lower registers,
upper registers, both upper choices and the read result repeat.
Tap 10 has the opposite starting bit on these next two paths.

## The raw comparisons

**B selects a whole instruction.** At the two issue times, every site
from −20 through the right tail agrees except −10. So in a diagnostic
copy, changing that single output of the decrement switches the upper
instruction for all future rounds. Both copies start with the same
upper registers. Each executes its respective [interleaved processor
operation](../tapped/README.md) every 24,576 ticks, visiting all sixteen states.
No instruction stream is supplied. The lower program is 231 and takes
1,536 ticks per step.

**B selects the write.** B=1 toggles D only. B=0 toggles Z only. This
comparison recurs every sixteen upper rounds after a single edit.
It concerns the marked rounds beginning at the identical upper input
(3,0). The intervening rounds follow the respective instruction tables.

**The next read selects the same destination.** For all four ways to
replace the two writes with D=d and Z=z, the raw site R holds

    if B then NOT d else NOT z

both 10 and 26 ticks later. In particular, flipping only the selected
output changes the read. Flipping only the other output preserves it.
The ordinary paths have d=z, so the comparison with independent values
is essential to demonstrate selection.

**R now makes a second choice.** At the 26-tick read, −18 and −19
hold 1 and 0. Q holds 1. Starting there, one tick takes Q to NOT R,
and two ticks take tap 10 to its old value XOR R. Flipping R alone
reverses both results. One source period of 393,216 ticks later,
tap 11 toggles if and only if the new tap 10 is zero. This comparison
also works by changing just one physical site at −22.

At even occurrences, including the two paths in the table, tap 10
starts at zero and tap 11 keeps its old value through the two-tick
step. Hence **exactly one** of these two further writes toggles its
target. Their write times differ. At odd occurrences tap 10 starts
at one and the same equations apply.

## Selection at every height

There is also a rule for **any** four consecutive taps A, B, D, Z,
starting at any tap i and time. Here the letters name the four raw taps
in order. One local round lasts 384·2^i ticks.

```sh
python3 -m research tapped_select 0
python3 -m research tapped_select 3
```

A always flips. There is a fixed value of B that enables a selected
write. At every such read, the newly written A chooses between B and D.
After a fixed one or three rounds, exactly the selected bit has
changed. Both choices and all four old combinations of D and Z recur
in every sixteen rounds. For the group starting at i=0, the enable
value is B=1. At tick 384, A=0 selects D. The pair B,D changes from
11 to 10 at tick 1,536. The same tick sees A=1 select B. The next
result is 00 at tick 2,688.

When B is selected, the change in D over the next two rounds is the
new B up to a fixed polarity. When D is selected, the change in Z over
four rounds is the new D up to another fixed polarity. This latter read
may have a two-round delay. These are changes of a physical receiving
bit, measured by XOR with its old value. The two reads use different
receivers. The read depends on just the selected value even under
independent logical edits of the two destinations. Each such edit
changes one tap and possibly intervening non-tap cells.

To find the timing, compare whether B and D change by different amounts.
Over four rounds B has two changes while D has an odd number. The
comparison therefore gives one or three successes. Over three-round
intervals starting at those same positions, the successes are shifted
and complemented. Choose the duration with three successes and exclude
the B value at the one failure. For the reads, the two-round change
of D has the same half-period as B. On a fixed parity of A they agree
up to a constant. Likewise the four-round change of Z agrees with D
on a fixed parity after choosing a delay of zero or two.

## A write becomes the next selector

The four-tap rule gives **arbitrarily long chains of actual selected
writes with an exit**, on that same orbit. Overlap the groups by two
taps. If a group selects D, its newly written D is exactly A of the
following group. That group reads it at the very tick of the write.
A selection of B ends this chain of observations.

```sh
python3 -m research tapped_chain 3
```

| Read tick | Input tap and bit | Write tick | Output tap and bit |
| ---: | --- | ---: | --- |
| 46,464 | 0 carries 0 | 47,616 | 2 receives 0 |
| 47,616 | 2 carries 0 | 52,224 | 4 receives 1 |
| 52,224 | 4 carries 1 | 70,656 | 6 receives 0 |
| 70,656 | 6 carries 0 | 95,232 | 7 receives 1 |

Starting from any time and group, prescribe n selections of D followed
by one selection of B. The chain begins less than 4^(n+1) local rounds
later. The first four rounds supply all combinations of A and B. Pick
the one that enables the write and takes the desired branch. To choose
the following group, shift the whole chain by a multiple of four of
these rounds. This preserves the first group's A and B and its write
rule. The following group's local round is exactly four times as long,
so induction gives the result. The physical replay uses this calculation
only to choose the initial read. All the data thereafter come from one
unmodified evolution.

At each link, a diagnostic copy changing the phase code of just the
selector tap interchanges the two write decisions. These are separate
tests at each link. The number of links determines which occurrence
is observed. The last B selection identifies the end of this chain.
The orbit continues.

## Scope

The controller and the repeating schedule are fixed. The same orbit
gives the upper pair two different instructions at interleaved phases.
The timing of this pair is predetermined. There is no general method
here for assigning independent instructions to arbitrary addresses.

An edited **phase code** at the output of tap 11 reaches arbitrarily
many higher taps. It changes only that tap among all the tap values,
and can also change intervening non-tap cells. The single-cell
comparisons through tap 11 are separate local tests of each link.
They do not assert that one original edit reaches every later tap.

## Check the construction

The replay tracks offsets −40 through 19 and supplies the periodic
right boundary at the correct phase. The moving-frame update needs
only the current bit and the next two bits on its right. The tests
also advance from every possible boundary phase.

| Lean proof | Content |
| --- | --- |
| [TappedPack](../../../Rule30/TappedPack.lean) | Parallel kernel checks on a finite strip with the exact periodic tail |
| [TappedSwitch](../../../Rule30/TappedSwitch.lean) | An earlier single change at tick 4,260 switches A18 and A7B |
| [TappedMuxCore](../../../Rule30/TappedMuxCore.lean) | Both upper instruction tables and their indefinite operation |
| [TappedMux](../../../Rule30/TappedMux.lean) | The lower instruction table, its zero branch, both emissions and repeated setup |
| [TappedMuxRead](../../../Rule30/TappedMuxRead.lean) | Write selection, full four-case read table and two interleaved phases |
| [TappedWide](../../../Rule30/TappedWide.lean) | A wider check to locate the next two taps |
| [TappedContacts](../../../Rule30/TappedContacts.lean) | Tap locations, activation and single-site sensitivity to R |
| [TappedSelect](../../../Rule30/TappedSelect.lean) | Raw write selection and both read timings at every four-tap group |
| [TappedSelectRead](../../../Rule30/TappedSelectRead.lean) | Actual selected writes, recurrence and logical edit comparisons |
| [TappedChain](../../../Rule30/TappedChain.lean) | Successive writes to the next selector at arbitrary depth, then a B choice |
| [TappedRelay](../../../Rule30/TappedRelay.lean) | Exact enable rule for tap 11, the second choice and the longer logical comparison |

```sh
lake build Rule30.TappedRelay Rule30.TappedChain
python3 -m unittest discover -s tests -p 'test_tapped*.py'
python3 -m research tapped_mux --early
```
