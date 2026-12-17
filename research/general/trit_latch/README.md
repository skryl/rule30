# A moving trit starts a stationary alarm

A Rule 30 program can move a three-state register across arbitrarily many packets and then drive an eight-cell alarm at a **fixed location**. The alarm can be observed continuously from time zero. On rejection it stays silent forever. On acceptance it rings once every 17 ticks forever.

For a three-state automaton use the [packet compiler](../packets/README.md). Append at most five packets to map rejecting states to 0 and accepting states to 1. This final packet sequence depends only on the acceptance table. The stationary receiver on the left depends only on the total packet count. Theorem `independent` checks that its entire initial half-line is identical for any two programs of the same length. Theorem `prefix_state` recovers every intermediate trit on the same orbit.

If the resulting program has m packets, watch for `00101011` at sites −6 through 1. The exact set of hits is empty on rejection and

```text
216m + 21, 216m + 38, 216m + 55, ...
```

on acceptance. [TritProgram.lean](../../../Rule30/TritProgram.lean) proves this for arbitrary binary input words with any transition table, initial state and acceptance set. See `Rule30.TritLatch.automatic` for the timing and `accepts` for the eventual alarm.

## Replay

```sh
python3 -m research trit_latch swap01 swap12 merge
python3 -m research trit_latch swap01 --initial 2 --accept 0 1 --full
lake build Rule30.TritProgram
```

The first command uses accepting state 1. The classifier adds three packets, making six in total. Starting in 0 or 1 produces hits at ticks 1317, 1334, 1351 and so on. Starting in 2 produces no hits. The script builds the part of the initial row needed by the observed space-time cone. With `--full` it also builds the entire controller and checks a period beyond its finite patch. The Lean proof covers all future ticks.

## One row for the entire run

Let T be 216m. Put the first register at site 1 + 110m, preceded by the m packets in reverse execution order. The leftmost packet begins at site 1 − T. Beyond the register use zeros.

The receiver occupies the rest of the line, from site −T leftwards. After a finite initial segment of 3320 + 143T cells, it repeats with period 816. The initial finite patch, including the packets and register, has 3336 + 31214m sites. All programs share the same two periodic backgrounds.

Each tick moves the dividing position one cell to the right. After T ticks the final register arrives at site 1. The receiver now occupies the nonpositive sites. It needs no external signal and the register's right continuation is unrestricted.

## Why the receiver can be programmed without evaluating the automaton

In coordinates moving right one site per tick, the local update at index j is

```text
new[j] = old[j] XOR (old[j+1] OR old[j+2]).
```

Look at the first two bits u,v of the first packet at the moving boundary. Only u and (u OR v) can affect cells to their left. These two quantities are the same for every sequence of packets and every initial register state until the final register arrives. A common sequence of representative pairs has period 12. Its packed value is 0xe659b0, two bits per tick starting at the low end.

So the receiver can be computed backward from the desired terminal state. Given the new cells and the two boundary bits, recover the old cells one by one from right to left by the same XOR identity. The proof uses the actual packet orbit as a reference. Everything to the right of the dividing position evolves independently of changes on its left.

[TritWire.lean](../../../Rule30/TritWire.lean) checks the boundary signal. [TritSilence.lean](../../../Rule30/TritSilence.lean) checks each triple of packets, every possible starting position within the first packet and all 216 ticks. [TritArrival.lean](../../../Rule30/TritArrival.lean) applies these checks at each stage. Close to arrival the alarm overlaps the moving boundary. Only the instants one and three ticks before arrival need a separate argument. In each case seeing the pattern would force a 1 at site −2 at arrival, where the receiver requires 0.

## How a moving bit becomes stationary

At arrival a common 21-tick sequence `110100100010001011111` at site 0 takes register states 0 and 1 into distinct sets of 13-cell prefixes. From then on site 0 follows the 17-tick word `11111101010000011`. The two possible responses at site 1 are

```text
stored 0   00000001001111110
stored 1   10100001001111110
```

The two responses agree whenever the command is low. When it is high, the OR in Rule 30 hides the response from site 0. This keeps the controller independent of the stored bit. At the beginning of each cycle the stored bit occupies site 1. The other seven alarm sites tag precisely that phase. The detector also stays silent during all 21 transition ticks.

[Latched.lean](../../../Rule30/Latched.lean) proves the periodic response by computing sets of possible right prefixes and checking closure for both choices of the unknown next cell. [TritLatch.lean](../../../Rule30/TritLatch.lean) proves the transition and the alarm test. [TritDock.lean](../../../Rule30/TritDock.lean) proves the entire timing theorem from the two initial half-lines.

The stationary controller's left tail can be found by continuing the temporal columns to the left using Rule 30 solved for its left input. After 296 columns the column pairs repeat with spatial period 816. Advancing time by one tick corresponds to a shift by 144 columns on that tail. A 144-cell inverse scan recovers the same pair for all four incoming bit pairs. [FixedProgram.lean](../../../Rule30/FixedProgram.lean) uses this to bound the extra patch needed per backward step. In the moving frame one of those 144 cells is absorbed by the shift, leaving 143.

## A separate stationary instruction set

[StationaryProgram.lean](../../../Rule30/StationaryProgram.lean) compiles a finite sequence of four-tick inversions and 32-tick read-and-load instructions. One raw input cell supplies the initial bit. The four-site detector `1001` reports the old value three ticks into each read. Two initial inversions preserve the bit, and one implicit final read clears it forever.

[LatchLaunch.lean](../../../Rule30/LatchLaunch.lean) connects the same instruction set to the 17-tick persistent register. Its eight-site detector `11001011` reports only the final bit, starting 22 ticks after the last instruction and then every 17 ticks. Theorem `prefix_read` recovers the intermediate bit at every command boundary.

All these constructions have bounded logical memory. The three-state machine's packet count is chosen at initialization. A cyclic tag system would still need to generate new instructions from its own evolving, unbounded tape.
