# I. Programs and finite control

[Reading guide](../README.md#reading-guide) · [Paper, p. 5](https://rule30.computer/rule30-computer.pdf#page=5) · [Interactive circuits](https://rule30.computer/#circuits)

## How the computer works

1. **Encode the data.** Eight cells hold two bits in the pattern `10A1AA0B`.
   The register moves one site left per tick.
2. **Write the program.** Each hex digit selects a two-input Boolean function.
   The compiler turns the program into a finite patch on a repeating left
   background. Each arriving pair of cells supplies one control pulse.
3. **Read a result.** After one to eight pulses the register is valid again.
   B holds the gate result. The instruction also clears, preserves or flips A.
   The next instruction uses both updated bits.

The [featured program](../research/general/register/README.md#run-a-56-instruction-program) uses **all
16 opcodes** to spell `RULE 30` in 56 instructions and 316 ticks. The browser
groups eight samples of B into each character. It keeps a transcript for the
viewer. The register retains only A and B. Try changing either initial bit.
The first byte changes, then instruction eight clears the register.

Lean verifies the [entire physical output](../Rule30/Print.lean) and the
[exact power of the instruction set](../Rule30/RegisterPower.lean). Arbitrarily
long programs induce just 28 different maps on the four possible final
register states. Repeated XOR counts modulo four. With one fixed instruction
block per letter and a test only on the final pair, even recognizing unary
lengths divisible by three is impossible. This bound is specific to the register.

## From gates to formulas

**[A programmable two-bit register](../research/general/register/README.md).** Rule 30 can
execute any finite sequence of the 16 two-input Boolean functions.
Lean verifies the whole register after every instruction, successive
NAND gates on an arbitrary finite input and a persistent final answer.
The input supplies a finite program. Data-dependent generation of
further instructions remains open.

```sh
python3 -m research register --gates 76e8a 11
python3 -m research register --nand 11010011
```

**[A compiler for any finite Boolean formula](../research/general/five_pulse/README.md).** Give the
compiler a formula. It fixes where to put ordinary copies of the inputs
among constant cells. A stream of three physical instructions acts on
five states. A single cell reports the answer at a time determined by the
formula alone. The delay bound grows as a tower of exponentials. The
proof handles formulas too large for direct replay.

## Finite automata

**Can Rule 30 run a state machine?** A separate [packet computer](../research/general/packets/README.md)
runs **any three-state deterministic finite automaton**. Two swaps and a
merge implement all 27 transformations of a three-state register, each
in at most five packets. For example, the two swaps alone let you
[compute the remainder of a binary number modulo three](../research/general/packets/README.md#try-a-divisibility-test).
A moving reader consumes the program in the initial row. It cannot edit
the unread packets.

**[Four packet machines](../research/general/packets/README.md).** One folds NAND, another applies
any one-bit operation, a third counts modulo three, and a fourth has
complete three-state control. The [proof](../Rule30/PacketPrograms.lean)
covers every prefix of every input on one orbit. Reproduce the packet
search with the AVX-512, AVX2 or scalar runner.

```sh
make wire_machine_fast
python3 -m research wire_machine_search all
python3 -m research relay trit swap01 swap12 swap12 swap01 swap12
```

**[Run a four-state automaton](https://rule30.computer/#circuits?demo=growth&mode=dfa&t=18390).**
The example recognizes words containing `101`. Try
[`00101`](https://rule30.computer/#circuits?demo=growth&mode=dfa&t=15350)
and [`00100`](https://rule30.computer/#circuits?demo=growth&mode=dfa&word=00100&t=15350).
The last letter takes the first run to state 3 and the second to state 0.
A final test gives the decision at site 4. Change the transition tables
to [test binary divisibility by three](https://rule30.computer/#circuits?demo=growth&mode=dfa&word=0213%2F1023%2F1%2F110&t=12310).

The [compiler](../research/general/duet_clock/README.md) handles **every four-state deterministic
automaton** and arbitrary finite words. The initial row contains one
action per letter. Each action writes both inputs of the next, in
3,040 ticks. The two periodic backgrounds are fixed. A second version
[proves first detection or permanent silence](../Rule30/DuetAutomaton.lean#L98).
An AVX-512 replay verified all 256 transitions on all four input states.

| Experiment | What to watch |
| --- | --- |
| [Six gates in three steps](https://rule30.computer/#circuits?demo=growth&mode=duetgates&t=3190) | AND and XOR write the next q and r simultaneously. |
| [Indefinite feedback](https://rule30.computer/#circuits?demo=growth&mode=duetloop&t=3310) | A shorter program repeats 2 → 0 → 1 → 3 → 2. This loop uses a program-dependent periodic tail. |
| [Stationary report](https://rule30.computer/#circuits?demo=growth&mode=duetwatch&t=16780) | The short program stays silent. [Flip one register cell](https://rule30.computer/#circuits?demo=growth&mode=duetwatch&flip=1&t=16721) to make it report. |

## What the state can store

The [two-output compiler](../research/general/dual/README.md) accepts a finite sequence of
arbitrary maps of a pair of bits. Each command writes both results
back for the next command. When the program ends, a fixed NAND
recurrence takes over. The [expanding array](../research/forward/array/README.md)
runs a growing number of old gates again at scheduled visits.

The [two-bit machine](../research/watch/duet/README.md) reuses a fixed amount of state.
A separate [growing register](../research/quad/command_pair/README.md) recovers two old
inputs after resets and uses them in five gates. Other verified results
include [three writes to one comparison address](../research/general/twin/README.md),
[simultaneous scanner readback](../research/compass/parallel/README.md),
[arbitrary-width addition](../research/general/ring_scan/README.md),
[permanent control of a detector’s timing](../research/quick/lifetime/README.md),
[one-scratch Boolean compilation](../research/transit/actions/README.md) and a
[bound on physically reachable actions](../research/transit/entropy/README.md).
The central open problem is how one finite program can repeatedly
retrieve and update an unbounded amount of data.

---

Next · [II. Signals and feedback](signals.md)
