# A two-phase program store with one release command

[Replay two counter programs and a generated zero test on Rule 30](PrimeSwitchReplay.md)

[A running five-way test that writes the next operand](Cycler.md)

[Scan successive counts and preserve the unused suffix in two permanent modes](CyclerTwinPulseScan.md)

[P-complete command prediction on an explicit five-rule queue](Processor.md)

[PSPACE-complete binary prediction on a compressed five-rule queue](Complexity.md)

[Write a stack from two independent streams and pop its ternary sums](Pair.md)

[Compare two stacks, accumulate a register and dispatch on the computed total](Weighted.md)

[Launch any binary program when two independent stacks agree](Compare.md)

[Why even finite Boolean combinations of context-free grammars cannot predict exhaustion](Pump.md)

[Two independent counters exchange places on the running binary source](Rotate.md)

[A binary finite-state lower bound from two three-way modes](Valuation.md)

[Four nine-sweep divisions and an exact restriction on data choices](PressureNine.md)

[A 43-sweep stack operation and a 51-sweep three-way version](PressureShort.md)

[Which repeated units can read two digits?](Pressure.md)

[Three-way stack dispatch and a general controller check](Base25Switch.md)

[Two divisions, 24 sweeps to merge and 21 to restore](Base25.md)

[A controller budget independent of the passive stores](Combined.md)

[Both controllers running on the same clock](Joint.md)

[Searching for recurrent calls with three changing words](Prism.md)

[Inferring the passive histories and storage unit together](Infer.md)

[One-sweep equivalence and a single seed for unframed controllers](Fold.md)

[Searching a single seed for an entire controller table](Seed.md)

[One end controller for an arbitrary stack](Ages.md)

[One cyclic tag command in twelve sweeps](Calls.md)

[Independent senders that sort bits by deadline](Broadcast.md)

[One ratio that could exclude all fixed-cost unary countdowns](Power.md)

[How much a returning controller can hide](Normal.md)

[Finite phase control and the size of a closed signal alphabet](Channel.md)

[Two programs exchanging bits to add binary numbers](Exchange.md)

[Two competing timers with independent continuations](Race.md)

[A data-changing transfer loop with a zero exit](Transfer.md)

[Seven instructions and a rewritable test register](Reusable.md)

[A cyclic test that returns on zero](Latch.md)

[Finite whole-queue tests for unbounded counters](Sample.md)

[Two live counters and the finite regeneration test](CM2.md)

[Rewriting a binary register and rereading its population](Memory.md)

[Why a uniform unary countdown cannot drain](Countdown.md)

[Adding one and reading a five-way branch](Odometer.md)

[Reducing cyclic regeneration to a search over marked letters](Anchor.md)

Choose any two finite successor states X and Y of the original
[five-rule FIFO](../../forward_loom_bobbin/fifo/README.md). Each
specifies the entire ordered queue of high residues and its write
cursor. Load one page encoding both states. Without a pulse the page
runs forever, switching between two binary tapes of equal length. It
reconstructs its original bits every second sweep.

A **single extra high at index 23**, counted from zero, selects the
current page. Six sweeps later the FIFO is exactly X on the even page
or Y on the odd page. Every subsequent sweep follows this chosen
state. The pulse position works for every pair of queues.

[Storage and decoding proof](../../../Rule30/BobbinLogicReturn.lean) ·
[Binary port and continuations](../../../Rule30/BobbinLogicReturnPort.lean) ·
[Generated release](../../../Rule30/BobbinLogicReturnSignal.lean)

## Two ways to start

* **Ordinary input.** Put a signal prefix of depth n before the same
  page. Start with residue 3 and replace every 3 by 333033, n times.
  A zero stays zero. Each sweep removes one level, leaving the
  entering phase of the page at zero. At sweep n the queue begins
  with exactly one 3 before the stored page. That command moves the
  write cursor to 1. The page then decodes into X for even n and Y
  for odd n at sweep n+6. The tape drains exactly when the selected
  state does. No edit is involved.
* **Diagnostic.** Compare each regenerated page with the same tape
  bearing a high at index 23. The pulse follows five zero residues
  which disappear during decoding. This makes the two alternatives
  available at the same address on every return. The quiet run
  does not introduce such a pulse on its own.

## Why decoding works

Each bit of the [steering word](../../../Rule30/ForwardLoomBobbinDrive.lean)
for X occupies 40 residues, all from 0, 1 and 2. The second bank
holds the steering word for Y with 1 and 2 exchanged. Cursor zero
exchanges 1 and 2 on every sweep. At cursor one each active 40-residue
word produces one 3 or one 2 in five sweeps. The other bank vanishes.
The cursor returns to one after every word on each of these sweeps,
so arbitrary strings concatenate. The sixth sweep uses the 3s to
advance the write cursor and the 2s to print the selected state.

The phase choice can therefore steer actual source exhaustion. The
example below puts the empty state at cursor 1 on one page and a
permanently circulating pair at cursor 0 on the other. The page
occupies 2,225 binary cells. The prefix encodes a finite delay and
is consumed. Decoding also consumes the page. A mechanism that
regenerates such a page after a useful state change remains open,
as do universality and a general physical Rule 30 alarm.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return
lake build Rule30.BobbinLogicReturnSignal
```

## One high selects any of N independent programs

Take any positive N. Store N complete FIFO states on **one page**.
For every k from 0 through N−1, there is a port on this page such
that setting just that bit high starts state k after **7 + 5N**
sweeps. Each port has a different address measured from the rear.
These addresses depend only on N. The unmarked page runs forever and
returns its entire binary tape and phase every two sweeps.

A separate [installation with a generated signal](../../../Rule30/BobbinLogicReturnIndex.lean)
puts the same depth-2m signal at any of the N cuts. After m returns the
active queue contains exactly one extra high residue there. State k
is reached after 2m + 7 + 5N sweeps. The signal's position and depth
are inputs. For an arbitrary list of X/Y programs, the proof matches
the complete binary queue and each later command once the chosen
program launches. For arbitrary binary Bobbin tapes the code from
[FIFO](../../forward_loom_bobbin/fifo/README.md) preserves exhaustion.

### How addressing works

1. A [packet](../../../Rule30/BobbinLogicReturnSplit.lean) can hold
   **two arbitrary words** U and V. A phase-3 high before the packet
   makes its seven write phases 1111111. It prints V. A high after
   the packet makes them 0111111. It prints U. Both routes return
   their phase sequences so adjacent packets compose.
2. The [page](../../../Rule30/BobbinLogicReturnArray.lean) contains a
   decoder and N−1 input packets. The latter emit a true field before
   the high and a false field after it. Seven sweeps produce the
   decoder followed by N−1 fields with exactly k true values.
3. Every five sweeps the [decoder](../../../Rule30/BobbinLogicReturnBranch.lean)
   reassembles one of two controllers and consumes one field. That
   field sets the next branch phase to 1 or 3. After the last field,
   the last branch prints the entire selected queue and its cursor.
4. [Binary addressing](../../../Rule30/BobbinLogicReturnAddress.lean)
   proves the idle recurrence, the distinct offsets and the exact
   exhaustion equivalence for each one-bit variant.

For example, this [six-program installation](bobbin_logic_return_index.py)
uses 319,460,255,703,774,350 binary positions. Each row is a separate
ordinary run. At sweep 37 the entire state is as shown.

| High distance from rear, counting from 1 | Cursor | Ordered high residues |
| ---: | ---: | --- |
| 65,673,811,773,922,127 | 1 | empty |
| 101,063,079,998,702 | 0 | 12 |
| 155,722,075,277 | 4 | 0 |
| 241,751,852 | 3 | 1234 |
| 388,427 | 0 | 43 |
| 2 | 2 | 104 |

The replay stores repeated binary subwords once. Every sweep only
uses the five appendants and the command phase. The order of growth
in N for this decoder is exponential. This index alone supplies no port selection from a
computed address or autonomous reload.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_index
python3 -m research.bobbin.logic_return.bobbin_logic_return_index --returns 2
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_index
lake build Rule30.BobbinLogicReturnIndex
```

## A computed pulse chooses an entire program

Choose any two X/Y programs X and Y. The [gate](../../../Rule30/BobbinLogicReturnGate.lean)
has a fixed controller for X and Y, followed by two separate
fixed-width operand fields q, p. The program computes **p AND q**.

* At sweep 15 the cursor is zero and the queue of highs is one common
  packet with one extra residue 3. The computed 3 appears immediately
  **before** the packet on input 11 and **after** it otherwise.
* At sweep 23 the selected steering word has printed the complete
  high positions for the launch. At sweep 24 both the binary tape and
  the active command agree exactly with the start of the selected
  X/Y program. All later commands agree as well. Exhaustion is
  equivalent to exhaustion of that program.

For example, X = 10 and Y = 1001 require 291,508,446,746 initial bits
in all four runs. The [binary replay](bobbin_logic_return_gate.py)
gets 5,040 high positions in the common packet. On input 11 it finds
the extra 3 at index 0 and the first command of Y at raw time
816,842,009,585.

The controller stores both possible marked pages in a finite decision
tree. This proves a computed two-way launch, with neither input
field choosing a pulse location directly. Each launch consumes its
packet. An autonomous loop that regenerates the controller and
packet remains open.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_gate
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_gate
lake build Rule30.BobbinLogicReturnGate
```
