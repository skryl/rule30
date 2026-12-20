# A stationary register with a conditional READ

The register lives at **site −19**. Every 96 ticks one physical bit
from site −39 is added to it. The sum becomes the next register
value. A separate site records the carry. No observer chooses
which transition to take.

A three-instruction language lets the program choose when to report
the live register. All three commands take 288 ticks. A READ returns
the register to its incoming value. Its detector fires only when the
register was high. Monitoring one fixed word on every tick works
across arbitrarily many commands.

| Command | Addends in order | Effect | READ detector |
|---|---|---|---|
| H | 000 | Hold | Silent |
| F | 010 | Flip | Silent |
| R | 110 | Test, then restore | Pulse at +96 on a high input |

The [Lean result](../../../Rule30/LampStopBorrowToggleRead.lean)
covers every tick, including between operations and after earlier
hits. For this language watch sites −36 through −9 in increasing order
for `0010101011000111100110000100`. The middle seven cells can only
match at a 96-tick boundary. The rest distinguish the previous and
upcoming addends. The only adjacent pair of ones in the instruction
stream is inside READ.

## A finite program with fixed surroundings

Add `--closed` to install exactly the requested instructions with
alternating cells on the left and zeros on the right. The initial
patch occupies sites −23 − 1152n through 0 for n commands, including
the 24 cells of the register. The western part of that patch is the
same for either initial bit.

```sh
python3 -m research.general.lamp_stop.borrow_toggle_read FFHFRRFRHF --closed --extra 4096
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle_closed
```

After 2,880 ticks the program ends. Its only positive READs occurred
at ticks 1,248 and 1,536. The extra 4,096 ticks are a replay check.
The [finite program proof](../../../Rule30/LampStopBorrowToggleScript.lean)
guarantees silence forever after the last instruction. Even an
arbitrary initial eastern continuation is allowed.

The [boundary proof](../../../Rule30/LampStopBorrowToggleBoundary.lean)
handles the last twelve ticks before the end using the seven central
cells. Afterward site −36 is permanently high, which excludes the READ
marker. The [carry proof](../../../Rule30/LampStopBorrowToggleEnd.lean)
checks all eastern possibilities until the checkerboard grows far enough
to exclude the shorter carry marker as well.

## The half-adder underneath

At every multiple of 96 ticks, the following [physical equalities](../../../Rule30/LampStopBorrowToggleAdd.lean)
hold with s the old value at −19 and a the current addend at −39.

| Time within an addition | Site | Value |
|---|---:|---|
| +0 | −19 | s |
| +0 | −39 | a |
| +48 | −8 | s AND a |
| +72 | −2 | s AND a |
| +96 | −8 | s AND a |
| +96 | −19 | s XOR a |

The two outputs at +96 are simultaneous. There is also a separate
[carry detector](../../../Rule30/LampStopBorrowToggleWatchRun.lean)
for this lower-level program. Check `0110101` at −19 through −13 on
every tick. Exactly the additions with a carry produce this word,
24 ticks after the addition starts. Internal carries can occur during
a program that never uses READ.

## Why the same input works for either register value

A 96-tick addition has [four 24-tick parts](../../../Rule30/LampStopBorrowToggleCode.lean).
Each part starts with a new 24-cell word at sites −23 through 0.
The incoming bit can change both that word and its moving boundary
during the next 24 ticks.

1. The [border check](../../../Rule30/LampStopBorrowToggleVerify.lean)
   allows arbitrary material to the east. It verifies the pair
   on the moving boundary up to the equivalence of 10 and 11.
   Both pairs have first cell 1 and OR equal to 1, so they act
   identically on the entire region to their west.
2. The [compatible pairs](../../../Rule30/LampStopBorrowToggleCompatible.lean)
   give the same western input for the two different next words.
   [Matching the inverse](../../../Rule30/LampStopBorrowTogglePair.lean)
   also checks the boundary entering all remaining data, so this
   agreement holds for arbitrary future commands.
3. The [compiler](../../../Rule30/LampStopBorrowToggleProgram.lean)
   uses the zero branch of each addition independently. It receives
   no running sums. Only the initial 24-cell word depends on the
   initial register. [Execution](../../../Rule30/LampStopBorrowToggleRun.lean)
   proves that all subsequent words on the orbit correspond to
   the actual running sum.

There is a direct [one-cell diagnostic](../../../Rule30/LampStopBorrowToggleIntervene.lean).
When the addend is 1, site −10 holds the incoming bit at +46.
Inverting just this generated cell makes the entire western region
follow the opposite execution from +48 onward at the record boundaries.
The original run makes no edits.

## Replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_toggle 01011001
python3 -m research.general.lamp_stop.borrow_toggle_read FFHFRRFRHF
python3 -m research.general.lamp_stop.borrow_toggle_read FFHFRRFRHF --flip 142 -10
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle tests.python.general.test_lamp_stop_borrow_toggle_read
lake build Rule30.LampStopBorrowToggleRead Rule30.LampStopBorrowToggleAdd
```

The [half-adder replay](borrow_toggle.py) gives register trace
`001101110`, carry bits `00010001` and alerts on ticks 312 and 696.
The [READ replay](borrow_toggle_read.py) reports at ticks 1,248 and
1,536. Both consecutive READs of the high bit succeed. The later
READ sees a low bit and stays silent. A single change to site −10
at tick 142 moves the only report to tick 2,112.

The replays build the exact finite light cone needed for their samples.
The theorem allows infinite command streams. For an eventually
periodic stream the western material is eventually periodic with
the same tail for both initial register values. The period bound
can depend on the program. Arbitrary infinite data may require a
nonperiodic exterior.

This is a one-bit state machine. The same stored bit affects
unboundedly many later operations, while the addends come from the
installed stream. A further step would be to use the new carry to
select subsequent operations or to update another independent
register.
