# Circuit value on the five-rule source with explicit binary input

**Predicting whether the queue is empty after a unary number of
ordinary commands is P-complete under logspace many-one reductions.**
The rule table is fixed. The entire initial queue is a literal binary
word. This also gives P-hardness of eventual exhaustion and of one
binary bit after a prescribed number of sweeps. Membership in P for
the latter two problems is not established here.

The [Lean reduction](../../../Rule30/BobbinLogicReturnProcessorBound.lean)
couples a polynomial bound on the expanded word with correctness at
a common time for all circuits of a given size. After that many
commands, the **entire** queue is empty for true and `01000` for false.
The [terminal theorem](../../../Rule30/BobbinLogicReturnProcessorHalt.lean)
also shows that a false result runs forever. One variant dispatches
to either of two arbitrary complete source states.

This is a result about the five-rule cyclic tag source. It is distinct
from the [PSPACE-complete compressed queue problem](Complexity.md).
It neither proves P-hardness for ordinary Rule 30 prediction nor
constructs an indefinitely reusable program. The circuit consumes
what was prepared for its gates.

## An example with fan-out

Use the fixed cyclic list `10000, 00100, 01000, 0, 00110`. Pop one
bit per command. On a high append the current word. In either case
advance the command index modulo five, starting at zero.

A circuit is a list of constants and zero-based pairs. A pair computes
NAND of the two indexed earlier instructions. Equal indices implement
NOT. Both operands may be used by any number of later instructions.
An out-of-range reference reads false. The final instruction supplies
the output. For example this program computes XOR.

| Gate | Instruction | Effect |
|---:|---|---|
| 0 | x | First input |
| 1 | y | Second input |
| 2 | (0,1) | NAND(x,y) |
| 3 | (0,2) | Reuses x and gate 2 |
| 4 | (1,2) | Reuses y and gate 2 |
| 5 | (3,4) | XOR(x,y) |

A sweep consumes exactly the bits present at its start. A run with m
instructions preceding the final one reaches the terminal queue at
sweep 10m+1. The source command index then equals 1 modulo five.
The false queue repeats every five commands.

| Input | Initial bits | Commands through sweep 51 | Queue |
|---|---:|---:|---|
| 00 | 1,200,215,311 | 11,521,775,946 | `01000` |
| 01 | 1,200,215,976 | 11,568,058,246 | empty |
| 10 | 1,200,215,451 | 11,576,872,811 | empty |
| 11 | 1,200,216,116 | 11,623,006,746 | `01000` |

These are the expanded counts. The replay shares repeated binary
fragments to save memory. The smaller one-NAND examples below are
also checked by directly materializing and consuming the entire queue.

| Input | Initial bits | Commands through sweep 21 | Queue |
|---|---:|---:|---|
| 00 | 54,921 | 252,951 | empty |
| 01 | 55,586 | 259,686 | empty |
| 10 | 55,061 | 283,056 | empty |
| 11 | 55,726 | 289,991 | `01000` |

## The mechanism

The exact [sweep calculus](../../../Rule30/ForwardLoomBobbinFifo.lean)
stores the positions of high symbols modulo five and the absolute
write cursor modulo five. At cursor p, high residues 0, 1 and 2 emit
p, p+2 and p+1 respectively. Residue 4 emits p+2 then p+3. Residue 3
emits nothing and advances p by one. Only residue 3 changes the cursor.

At a cut in a high-residue word, record the cursor entering on each
sweep. A segment transforms this history into its outgoing history
and leaves an ordered word of descendants. Adjacent segments compose
left to right. This tracks the actual orbit once the outgoing history
shifted by one time step equals the incoming one. There is no input
of phase data after initialization.

### One packet per stored bit

The [packet library](../../../Rule30/BobbinLogicReturnProcessor.lean)
uses ten consecutive cursor values. The strings below denote histories
of phases, except where explicitly named as high residues.

| Bit | Waiting history P | Firing history Q |
|---|---|---|
| 0 | `1040001040` | `1040001140` |
| 1 | `1401401040` | `1401401140` |

Both waiting histories transmit each of the raw digits 0 and 2
unchanged, keeping the history itself fixed. The guard of high residues
G=`10020001111` changes either P to the corresponding Q and disappears.
Four copies of G change Q back to P and disappear. On Q the following
five tokens over 0 and 2 each emit a single high at the prescribed
residue, restoring the history.

| Desired residue | Token |
|---:|---|
| 0 | `2` |
| 1 | `002000` |
| 2 | `020000` |
| 3 | `0002000200222200` |
| 4 | `0002200020022200` |

Write E(w) for replacing each digit in w by its token. The same
encoded payload survives an arbitrary sequence of waiting packets.
G and its closing guard release it on either value of one packet.

### Addressing a later bit at polynomial cost

The key [delay theorem](../../../Rule30/BobbinLogicReturnProcessorDelay.lean)
provides D(n,w) which crosses any n unknown bits without disturbing
them, then leaves exactly w. D(0,w)=w. For n>0 put
a=⌊(n−1)/2⌋ and b=⌊n/2⌋, so n=a+1+b. Use

    D(n,w) = D(a,G)  E(D(b,w))  D(a,GGGG)

During the first a packets the middle word is inert. The two smaller
timers deliver the guards. They release D(b,w) on the next packet
and vanish. The final b packets elapse and w is delivered.
All three nested timers have at most half the original delay. This
avoids inserting an additional expansion layer for each earlier bit.

A different [read packet](../../../Rule30/BobbinLogicReturnProcessorRead.lean)
selects one of two arbitrary literal words from the bit at hand.
Ten fixed short words act on the first eight phases. Each emits
one prescribed digit on its selected arm and nothing on the other arm.
A fixed two-phase converter handles the remaining phases. Neither
branch changes the bit. The [addressed gate](../../../Rule30/BobbinLogicReturnProcessorGate.lean)
delays to the first operand, reads it, delays to the second and reads
that. One final delay reaches the destination slot. Sorting the two
operand indices is valid because NAND is symmetric.

### Storing results and closing the orbit

A [forward page](../../../Rule30/BobbinLogicReturnProcessorProgram.lean)
uses these reads to change the next false packet into the computed
packet. Each later gate sees all preceding values. The final output
page chooses a word of high residues. In the terminal version this
is empty for true and `2` for false.

The program then contains one reverse page per earlier gate in
reverse order. It reads the still-intact earlier operands to clear
that gate and change its packet into R=`0400010401`. The chosen
output word has already passed all the packets, so the reverse
pages leave it intact.

R is a one-place rotation of the false packet P₀. The identity
`1 R^m = P₀^m 1` makes the packet history close on the actual
source started at write cursor 1. The installation represents each
high residue j with a five-bit block whose only high is at position j,
then adds one low. After 10m sweeps the exact state is the selected
word at cursor 1. Its next sweep empties or prints the five-command
loop. Replacing the final payload with an inverse of a chosen target
under one ordinary sweep permits dispatch to either of two arbitrary
states at sweep 10m+1, with no residual gate code.

In the [display variant](../../../Rule30/BobbinLogicReturnProcessorBinary.lean)
the output word contains two or three copies of 3. A single terminal
marker at residue 1 survives all R packets. The output word sets its
next residue to the answer bit. At sweep 10m+2 the whole binary queue
is `10000` for false or `00100` for true.

## Proof of the complexity claims

Let the decision instance be the explicit binary queue w and a unary
number t. The question is whether the queue is empty after t commands,
counting an exhausted run as remaining empty. Direct FIFO simulation
takes polynomial time and at most |w|+4t cells. The classical
[circuit value problem](https://doi.org/10.1145/990518.990519)
is P-complete under logspace reductions. Use a topologically listed
bounded-fan-in NAND circuit with constant input gates. Ordinary Boolean
gates are replaced by fixed NAND patterns, with references recalculated
by rescanning the input. No circuit values have to be calculated.

**Expanded cost.** For |w|≤M and M≥44 the delay lengths are at most
18·max(1,n)⁵·M. At n=1 the two guards cost 55 and E costs at most
16 per digit. At n≥2 the three recursive contributions are bounded
by 1, 16 and 1 times the bound at half the delay, and 18≤2⁵.
One addressed read has at most 506 digits per output digit on each
of two arms. Allowing a read followed by another read and a final
delay gives the following conservative [page bound](../../../Rule30/BobbinLogicReturnProcessorCost.lean).

    F(m) = 20000 max(1,m)^5
    page(m) = 44 F(m)^3
    width(m) = 5 ((2m+1) page(m) + 1) + 1

Width counts the fully expanded binary symbols. There are two pages
per stored gate and one answer page. This gives degree 16 in m, with
large constants. No attempt is made to optimize this upper bound.

**Commands.** Every packet construction checks the output high count
against its input high count. Thus the number of highs cannot grow
between the ends of successive ten-sweep packets. In an intermediate
sweep at most two highs descend from each old one. The
[command bound](../../../Rule30/BobbinLogicReturnProcessorTime.lean)
shows that sweep 10m+1 is reached by time (10m+1)·512·|w|.
A single time for every circuit of this size is therefore

    time(m) = 5 ((10m+1) 512 width(m)) + 1.

Its phase is 1 modulo five. At that time the raw queue is still empty
or has returned to `01000`, respectively. This proves hardness for
ordinary commands. Observing the second bit with absence interpreted
as false gives the complementary problem, also P-complete by closure
of P under complement. Eventual exhaustion is P-hard by the same
reduction. Its decidability is a separate question.

**Uniformity.** A logspace transducer can print every binary symbol
of the expanded program, followed by the unary time. Iterate the page
indices forward, emit the answer page and iterate backward, retrieving
each gate and the two indices by rescanning. Each page has at most two
reads and three nested delay segments on any root-to-leaf path.
The balanced delay tree has depth O(log(m+2)) and three child choices
per level. Traverse it with a stack of child indices only. Recompute
each delay parameter from the page's indices and the stored path when
necessary. A path carries only O(log(m+2)) fixed letter substitutions
from the guard encoding and read branches. For each base digit expand
these by a second depth-first traversal with constant branching per
level. This again needs one constant-size child index per level.
The current node and counters can be recovered by replaying the paths
in logarithmic space. Print one five-bit block per emitted digit,
then the extra low bit. The fixed-degree polynomial time and its unary
output counter need only logarithmically many bits. Thus the output
is polynomial in the original circuit size and the reduction uses
logarithmic workspace.

Lean verifies the circuit semantics, the polynomial lengths, the
command deadline and the joint reduction. The logspace transducer
argument, P membership and the citation of circuit-value hardness are
outside Lean.

## Physical scope and next question

The older [Rule 30 moving-queue reader](../../../Rule30/ForwardLoomBobbinMachine.lean)
can be applied to these source words. Its report depends on an external
search. Its [installation](../../../Rule30/CompassQueueEncoding.lean)
uses a rank-dependent patch and makes no polynomial-width promise.
The fixed command time above is for the binary source. There is no
fixed physical alarm or polynomial Rule 30 simulation in this result.

The next question for the source is whether the waiting and firing
mechanism can manufacture a later gate page, so the same program can
advance through an unbounded number of instructions without receiving
one initial page per gate.

## Reproduce

```sh
lake build Rule30.BobbinLogicReturnProcessorBound
python -m research.bobbin.logic_return.bobbin_logic_return_processor '[True,False,(0,1)]' --literal
python -m research.bobbin.logic_return.bobbin_logic_return_processor '[True,True,(0,1)]' --marker
python -m research.bobbin.logic_return.bobbin_logic_return_processor '[True,False,(0,1),(0,2),(1,2),(3,4)]'
python -m unittest discover -s tests/python/bobbin -p test_bobbin_logic_return_processor.py
```

The compiler is [here](bobbin_logic_return_processor.py). Use
`--literal` only on small inputs. The default simulator stores shared
fragments of the same binary word and executes the five appendants at
the actual phases. The language of the reduction uses the full word
in either case.
