# A live register combines successive generated Queue marks

Pine carries one physical bit through **arbitrarily many Queue
jobs on a single ordinary Rule 30 orbit**. Each job starts a
fresh Queue tape. Its generated mark and the incoming bit jointly
determine the next physical bit. After the last job a stationary
six-site detector reports the result or stays silent forever.

Import Rule30.HiddenTilePineLiteral. The namespace is
Rule30.HiddenTile.Pine.

## What is computed

The binary input consists of one selector s followed by a finite
list of bit pairs cb. Each pair supplies a control c and the tape
0b. At job i let M be the mark on the third launch of that tape.
Then [State.transfer](../../../Rule30/HiddenTilePineChain.lean) gives the
following physical update.

~~~text
s' = (s XOR c) AND M
~~~

On each tape the three cyclic appendants are (ε, 1, ε) with
phase 2 marked. The first instruction removes the initial zero.
The writer reads b, appending 1 exactly if b is one. The third
launch is empty or reads that generated one. Therefore M equals
b. The selector enters the receiver separately from the tape.
It does not change which commands the job executes.

This can make a generated mark either necessary for detection or
necessary for silence. For example, from selector 1 the two jobs
01, 11 give states 110 and silence. Removing the first generated
mark by changing that job to 00 gives 101 and detection. With
all jobs 01, detection requires every generated mark.

## Sites and times

With k jobs, the initial selector is at J = 854 + 115126k. For job
i, starting at zero, set j = J − 7156i, t = 9815i and h = j − 7157.

| Tick | Site | Role |
| ---: | ---: | --- |
| t | j | Incoming selector s |
| t + 1 | j − 1 | s XOR c |
| t + 5492 | h + 66 | Original b on input tap 4 |
| t + 5498 | h + 72 | Writing head |
| t + 5546 | | Empty third launch if b is zero |
| t + 6282 | h + 849 | Generated marked one if b is one, physical polarity zero |
| t + 9815 | h + 1 | Outgoing selector s' |

[Ready.start, write, read and moves](../../../Rule30/HiddenTilePineQueue.lean)
give the complete raw parses, table read and waits on the actual
moving strips. The shared two-tick reader uses the calibrated
[Mast](../mast/README.md) reference. Its only function is to
identify the physical commands.

Check **000000 at sites −14 through −9** on every ordinary tick.
[State.correct and State.accept](../../../Rule30/HiddenTilePineAlarm.lean)
prove that the first hit is at tick 5529 + 744011k for a final one.
A final zero gives permanent silence. The patch has 22925 + 3091170k
cells between fixed periodic exteriors, as proved by
[bounds](../../../Rule30/HiddenTilePineCode.lean).

## How one job feeds the next

A two-cell preparation below a bit on site j puts c at j−2 and
zero at j−1. One ordinary tick later j−1 holds s XOR c. All cells
farther west can be prescribed independently by left permutivity.
Repeat this operation for the 17 control values 11110010101001101,
in that order, 323 times. The two starting values lead to two
different long eastern strips. Whenever a known top cell is high,
the next unknown neighbor is masked. The certified strip grows
from just one bit to at least 2675 bits for either input.

[Entry.ready and Entry.output](../../../Rule30/HiddenTilePineJoin.lean)
connect this strip to the new Queue job. At launch it starts at
h + 1665. Its western end lies outside the Queue comparison and
table cones through both possible third launches. Farther into
the evolution, its interaction with the generated result changes
the state stored by the receiver. A two-tick release as in
[Fir](../fir/README.md) exposes that state as a new selector.
Every cell strictly west of the new selector can again be
prescribed independently of the incoming bit. This is the
composition step. The final transfer uses the
[Pivot Port](../../compass_bell/crest_pivot_port/README.md) terminal.

## Literal inputs and interventions

The installation uses backward passes through known controls.
No intermediate result is evaluated by the installer. Altering
a later job may change many initial cells. Nevertheless,
[tape and control](../../../Rule30/HiddenTilePineLiteral.lean) show that
changing b alters exactly one site on the entire row at launch.
Changing c likewise alters exactly one site at t + 1. These hold
after any prefix. The first selector is one literal initial cell.

For any job with b = 1, a single flip on its writer or generated
head in a separate run removes every positive-head parse at the
chosen command. Either change makes the outgoing selector zero.
All later jobs run from that state with their original data.
[State.vetoWriter and State.vetoChild](../../../Rule30/HiddenTilePineVeto.lean)
give the exact first date or permanent silence for each such run.
If the ordinary output of that job is one and every later tape
has b = 1, either edit reverses eventual detection by decisive.

The number of jobs is supplied at installation. The handoff
passes a register bit between separate Queue jobs. A single raw
Queue with an unknown number of generated commands, unbounded
tape growth and a physical halt detector remains open.

## Replays

~~~sh
make hidden_tile_pin orbit_fast
python3 -m research hidden_tile_pine 10101
python3 -m research hidden_tile_pine 10101 --veto 0 child
python3 -m research hidden_tile_pine 10101 --veto 1 child
python3 -m research hidden_tile_pine 01111011101 --short
python3 -m unittest discover -s tests -p test_hidden_tile_pine.py
~~~

The full two-job example uses 6,205,265 cells. It gives 111
and first hits at 1,493,551. The generated-head changes give
100 and 110 respectively, both silent. The two corresponding
writer changes give the same results. Full replays include the
distant terminal. Short runs omit it while retaining every
live gate, checking both the generated 2675-cell strip and the
selector on each job. The short five-job example gives 010011.
