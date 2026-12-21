# A live seven-sweep return on the five-rule source

This [example](bobbin_logic_return_cycler_twin_wave.py) satisfies
the [two-population frame test](CyclerTwinDuo.md). It retains a
bank of arbitrary size at every live return. A second input selects
between that cycle and a signal in the binary command stream.

The table is small. State 0 preserves the current bit, moves right
and enters state 1. In state 1 a blank sends the head back left to
state 0 without changing the tape. A high in state 1 halts. Starting
at state 0 the machine thus visits at most two cells. The continuing
branch leaves the bank unchanged and never consults a new digit.
The example does not give a general writable tape.

## The two histories

Use the following words of high residues. The literal binary input
has one `1` at offset d in each five-bit slot for a label d, followed
by four final zeroes. The rear write phase is 4.

~~~text
L = 23342342133413434242014
R = 01312101
X = 013121010342403412123342342133413434242014
U = X^25
D = 333
F(n,m) = L U^n D^m R
~~~

If m=5y, seven sweeps return exactly the high residues F(n,0)
at rear phase 4. Every further seven sweeps return the same bank.
The following local equations give the entering and exiting phase
histories for this case.

| Entering | Input | Exiting | Descendants |
|---|---|---|---|
| 4212320 | L | 1442113 | L |
| 1442113 | X | 1442113 | X |
| 1442113 | D^5 | 1442113 | empty |
| 1442113 | R | 2123204 | R |

The histories close because deleting the initial 4 of `4212320`
and appending 4 yields `2123204`. When m=5y+1 the history changes
already on the second sweep. The first surviving label changes
from 2 to 1.

| Entering | Input | Exiting | Descendants |
|---|---|---|---|
| 4020320 | L | 1223344 | begin with 1 |
| 1223344 | U | 1223344 | unrestricted |
| 1223344 | D^5 | 1223344 | empty |
| 1223344 | D R | 0203200 | unrestricted |

Here the last phase is 0. There is no required continuation on
this branch. Grouping 25 copies of X gives the needed phase
identity even for this different history.

## Frames and startup

Use radix 5. For state 0 with current bit b and western and eastern
numerals x and y, use F(5x+b,y). For the live state 1 use F(x,0).
All twelve choices of a live instruction and two neighboring
symbols pass. The left move can drop the eastern tail because
D^(5y) has the profile of the empty word. No later instruction can
probe that tail in this table.

A fixed loader for state 1 uses F(x,5y+b) and takes seven sweeps.
Its two populations are the western stack and the head followed
by the eastern stack. On a blank it returns F(x,0) and on a high
it emits the terminal marker. Both states are reachable within
one edge of the control graph. This gives an explicit witness
for the finite loader search without running an exhaustive search.

## A six-command signal

One can observe this example without identifying the ends of
sweeps. Look at the successive head bits consumed by the original
binary source and wait for **100011**. For m=5y it never occurs,
including windows crossing sweep boundaries. The low-case
verification tracks the longest prefix of the pattern matched
at the end of each part of a sweep, with an absorbing state for
a complete match. It checks the initial slots and the prefix,
repeated bank and suffix of each of the seven recurring rows.

For m=5y+1 the pattern occurs nine commands after the start of
row 6, numbering the input row 0. After five sweeps the prefix L
has descendants beginning with labels `0344`. Their four
appendants begin with `100000001100011`, placing the signal at
offset 9. This occurrence suffices even if another match is
earlier. The detector is a reader of the **source**. A physical
Rule 30 receiver and autonomous five-rule interpreter remain open.

## Replay

The replay checks the table in high residues. It separately
evolves the binary queue using only the five appendants. The
reported count of quiet commands is a finite sample.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_wave --n 1 --y 2 --cycles 4
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_wave
~~~

## How to find the return

The [native search](duo_arcs.cpp) starts with no supplied words.
For a period h, a vertex is a history of h phases. A directed edge
from s to t carries a nonempty word W such that sending W through s
gives the same word and exits at t. Edge words concatenate.

To generate edges, choose a single label d at any vertex and try
each occurrence of d in its own descendants. Suppose those descendants
are `a d b`. To retain the same letter at the same position,
expand a backward on the left and b forward on the right. Each
step consumes the next required letter and queues its descendants.
For backward traversal subtract the number of threes on each sweep
from the exiting phase to find the entering phase. If both queues
drain, the consumed words in their original order, with d between
them, form a returning word.

Take h=7 and limit each expansion to eight letters on each side.
Look for paths beginning with a 2 from a history `4 s` to `s 4`.
At each cut where the input and output prefixes have the same
length, seek a nonempty loop returning to that cut. Insert a pulse
of one to four threes and test for a leading 1. Finally take a
power of the loop that preserves the new history too. The program
prints the candidates tied for the smallest bank unit it found.
It takes one path per endpoint pair and caps the expansions, so
the result makes no global minimality or exclusion claim.

~~~sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/duo_arcs.cpp -o /tmp/duo-arcs
/tmp/duo-arcs 7 8
python -m unittest tests.python.bobbin.test_bobbin_logic_return_duo_arcs
~~~

## Lean

* [Wave.accepted](../../../Rule30/BobbinLogicReturnCyclerTwinDemo.lean)
  checks the table. [Wave.allTapes and retained](../../../Rule30/BobbinLogicReturnCyclerTwinWitness.lean)
  give the observation theorem and the exact returning bank.
* [Watch.silent](../../../Rule30/BobbinLogicReturnCyclerTwinWatchRun.lean)
  and [Watch.fire and detects](../../../Rule30/BobbinLogicReturnCyclerTwinWatchFire.lean)
  prove the command-level detector for arbitrary populations in
  the two residue classes and its halting interpretation at state 0.
* [Wave.positive and Watch.loaded](../../../Rule30/BobbinLogicReturnCyclerTwinLoaded.lean)
  prove success of the finite search by witness and the same
  detector's correctness with the shared loader at state 1.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinLoaded
~~~
