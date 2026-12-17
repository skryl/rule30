# A recurring two-input test in Bobbin

The ordinary five-rule cyclic tag program has a **125-cell active
queue that regenerates itself every 170 commands**. Each period
executes 42 high commands, covering all five rules. Ten highs delete
without creating a one. Another ten create two ones each. The phase
control is generated repeatedly by this same finite queue.

Two ordinary five-cell records in the queue can be set independently
to X = 01000 or Y = 00100. This gives a two-input gate with actual
exhaustion for AND. It also produces all sixteen Boolean functions
of the inputs at fixed commands.

| Inputs | Write times | New records | Eventual behavior |
| --- | --- | --- | --- |
| X X | 106, 116 | Y Y | Full active queue returns every 170 commands |
| X Y | 106, 117 | Y X | Survives forever at write phase 4 |
| Y X | 107, 116 | X Y | Enters a two-sweep FIFO cycle at write phase 0 |
| Y Y | 107, 117 | X X | First empty at command 15195 |

The times count commands from zero. In the recurring case the same
two high writes happen at 106 and 116 plus every multiple of 170.
The initial X records and the new Y records are at different places.
The input X records are also regenerated, so the next trial again
has two false inputs.

## The literal preparation

Concatenate these lines to get the recurring tape, starting at phase
zero. The second line has X records at offsets 105 and 115. These
are the only places to exchange X for Y.

    000110010000011001000100000010000110100000010000010001000001001000000100100000001100100000110100000001100
    01000100000100010000

The [replay](forward_loom_bobbin_rotor.py) uses the ordinary raw
command interpreter throughout. The Lean proofs also cover every
future command.

```sh
python -m research forward_loom_bobbin_rotor
python -m research forward_loom_bobbin_rotor --copies 7
python -m unittest discover -s tests -p 'test_forward_loom_bobbin_rotor.py'
```

## Why it comes back

Write C(s) for the concatenation of the Bobbin appendants indexed by
a string of residues s. Use three short strings

    F = 3423421334134
    M = 34242014013121010
    B = 342403412123

The body U is C(MB) and has length 125. The link V is C(F) and has
length 45. Scanning U at phase zero reads highs at residues FM and
writes V followed by C(M). Reading the newly written V at phase
zero gives high residues B and writes C(B), completing U. The
short queue consumes the entire generated link within the same
period. The same two identities prove that every longer initial
queue U(VU)ⁿ also returns after 170 commands. See
[Rotor](../../../Rule30/ForwardLoomBobbinRotor.lean) for the exact queue,
the full tip sequence and the five recurring high appends.

[Slots](../../../Rule30/ForwardLoomBobbinRotorSlots.lean) tracks both operands.
After 170 commands all four histories agree outside the generated
five-cell records at offsets 57 and 67. Each of these is Y for an X
operand and X for a Y operand. Thus the future exhaustion decision
can be made from these two **newly written** records with the same
surrounding queue in every case. Theorem `daughterResult` in
[Seven](../../../Rule30/ForwardLoomBobbinRotorSeven.lean) gives the exact
remaining time of 15025 commands on double X daughters. The other
three daughter tapes never empty. [End](../../../Rule30/ForwardLoomBobbinRotorEnd.lean)
proves survival or the first empty time by following each history.
For double Y input, 93 further generations after the initial sweep
give two remaining zeros at command 15193.

## All binary truth tables

In input order XX, XY, YX, YY, a 1 in the table means a high command
that writes the ordinary appendant at that phase. A 0 consumes the
head without appending. Each row uses a single date on all four
inputs. [Truth](../../../Rule30/ForwardLoomBobbinRotorTruth.lean) proves the
actual command equations for any function of two bits. Every date
lies after the two new records have been written and consumed.

| Function | Time | Function | Time | Function | Time | Function | Time |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0000 | 340 | 0100 | 595 | 1000 | 354 | 1100 | 344 |
| AND 0001 | 360 | 0101 | 607 | 1001 | 368 | 1101 | 773 |
| 0010 | 350 | XOR 0110 | 364 | 1010 | 611 | NAND 1110 | 357 |
| 0011 | 349 | 0111 | 385 | 1011 | 601 | 1111 | 343 |

## Seven whole sweeps inside five periods

The command-zero cut need not be the generation cut. Start instead
at command 136. [Seven](../../../Rule30/ForwardLoomBobbinRotorSeven.lean)
proves that the next seven full generations end at commands 258,
376, 499, 624, 747, 861 and 986. Their incoming write phases are
3, 1, 4, 4, 2, 1 and 1. Both the full queue and the starting phase
return after 850 commands.

Here is how the active cycle was found. Feed a short residue word
through seven sweeps with specified incoming phases, tracking the
outgoing phases as a second seven-digit word. Look for a return of
the residue word, allowing the outgoing phases to differ. Two
examples suffice. Let A = 3144211, D = 4212320 and let R denote
one left rotation.

* Word 40 returns under A and passes R⁴D on to the next piece.
* Word 3412 returns under R⁴D and passes R³A onward.

These identities hold at all cyclic shifts, with each returning
word taken at the appropriate generation. Five adjacent pairs with
shifts 0, 3, 6, 2 and 5 give the outgoing phases R¹⁵A = RA.
Consequently the final phase of each actual sweep supplies the
required incoming phase of the next. The resulting FIFO at command
136 is

    write 3, residues 403412123342342133413434242014.

The tests check the two component identities at all seven shifts.

## Control by a computed result

[Launch](../../../Rule30/ForwardLoomBobbinRotorLaunch.lean) joins the
[finite circuit compiler](../exact/README.md) to this
run. False enters the complete short recurring queue. True enters
the double-X daughter tape that exhausts 15025 commands later.
The branch is taken by the source without any external readout.

This gives a recurrent active source and a computed choice to enter
it or exhaust. The 125-cell clock regenerates its default test. A
different choice at some later period would require another mechanism.
The integer n in the longer preparation changes the queue size, and
does not schedule different bits. There is no compiler here for an
unbounded sequence of changing trials or for a general universal
machine. The statements concern the cyclic tag source. Realizing
these preparations and their effects in Rule 30 remains separate.
