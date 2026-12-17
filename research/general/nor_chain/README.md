# Carrying a NOR answer through an infinite sequence of commands

Each instruction starts with two command cells holding 0 and 1.
By their respective read times both cells hold the complement of
the incoming bit. Exactly one has changed. Each is read by a
physical NOR gate. The first answer determines the second command.
The second answer enters a programmed Boolean gate whose output
chooses the destination in the next instruction. This repeats
indefinitely on one ordinary Rule 30 orbit.

The input outside a finite interval is fixed. Repeat the 456-site
Flip packet on the left and use zeros on the right. The initial
selector and a finite program specify the middle. With this
background the destinations alternate forever after the program.

## Replay

Run from the repository root. The last two experiments change
one computed NOR answer in a separate copy.

```sh
python -m research nor_chain 1101 --extra 4
python -m research nor_chain 1101 --extra 4 --flip 0 a
python -m research nor_chain 1101 --extra 4 --flip 3 b
python -m unittest discover -s tests -p 'test_nor_chain.py'
lake build Rule30.NorInfluence
```

A program supplies one bit $y$ per command and a gate $f$. The
default gate is NAND. Use `--gates` for a string of hex truth
tables with bit index $2x+y$. The [packet compiler](../../forward/overview/README.md)
selects each packet using only $f$ and $y$. The initial selector
$x$ occurs at site zero followed by 001. One packet occupies sites
−456 through −1 and later packets continue to the left.

## The circuit inside a packet

Let $t=312k$ and $j=-144k$ for instruction $k$. Address $i$ in
the frame moving right by one site per tick is physical site
$i+u$ at tick $u$. Denote the right command address by
$R=-456k-13$ and the left command by $L=-456k-54$.

| Tick | Site | Address | Reading |
| --- | --- | --- | --- |
| $t$ | $j$ | $-456k$ | Incoming bit $x$, followed by 001 |
| $t$ | $j-13$ | $R$ | 0 |
| $t$ | $j-54$ | $L$ | 1 |
| $t+9$ | $j-4$ | $R$ | $\neg x$, between 1 and 0 |
| $t+10$ | $j-4$ | $R-1$ | First NOR answer $a=x$ |
| $t+36$ | $j-18$ | $L$ | $\neg a$, between 1 and 0 |
| $t+37$ | $j-18$ | $L-1$ | Second NOR answer $b=a$ |
| $t+312$ | $j-144$ | $-456(k+1)$ | Next bit $f(b,y)$, followed by 001 |

The 1 to the left of each command makes the Rule 30 update
$1\oplus(c\lor 0)=\operatorname{NOR}(c,0)$. For an ordinary
instruction, $x=0$ changes the right command from 0 to 1,
and $x=1$ changes the left command from 1 to 0.

The same table holds in a diagnostic copy with any new $a$ or
$b$ written at the answer tick. The first unmodified answer
is always $x$ and the second unmodified answer is always the
$a$ used. The next selector uses the actual $b$ present after
any change. The full sequence of unread packets remains intact.
Both answers can be changed independently at every instruction.

In particular one change to either answer suffices to exchange
all subsequent destinations on the alternating tail. On a general
program the difference persists through exactly the gates for
which $f(0,y)\ne f(1,y)$. This also explains the two changes
in the example. The third NAND command has external bit 0 and
resets either incoming bit to 1. It erases the effect of the
first change. The change at instruction 3 survives forever.

## Returning answers

In right-moving coordinates, the three cells around the answers
at their write times hold $0,a,x$ and $0,b,\neg a$. Thus two
more actual Rule 30 updates produce $a\lor x$ and $b\lor\neg a$.
The blank right tail implies that these triples recur at fixed
addresses even as new commands execute to the left.

For a simultaneous schedule use $K(0)=0$ and
$K(n+1)=K(n)+2^{515+912K(n)}$. For either $u=0$ or $u=1$, the
answers of all stages $2K(i)+u$ with $i\le n$ are present on
their original addresses during stage $2K(n)+u$. Use relative ticks
10 and 37 for the two answers respectively. The OR readouts are
repeated one tick later. The full suffix from the read marker returns
at each phase. Even a continuing sequence of diagnostic changes
preserves this schedule. The clock is a proof bound and grows too
fast for direct replay.

The ordinary computation has one carried bit. Both command cells
start with prescribed values. The old answers return while new
instructions execute, and there is no demonstrated connection
from the returning copies back to the active instruction. This
leaves the construction of a writable unbounded tape open.

## Lean proofs

All results use namespace `Rule30.NorPacket`.

| File | Main results |
| --- | --- |
| [NorPacket](../../../Rule30/NorPacket.lean) | Packed checks for all packets, operands and answer changes |
| [NorTraverse](../../../Rule30/NorTraverse.lean) | `first`, `second`, `complete`, `autonomous` |
| [NorChain](../../../Rule30/NorChain.lean) | `program`, `fixed`, `Circuit.pair`, `Circuit.cascade` |
| [NorArchive](../../../Rule30/NorArchive.lean) | `Circuit.receipt`, `Circuit.compatible` |
| [NorDirectory](../../../Rule30/NorDirectory.lean) | `Circuit.returned`, `Circuit.simultaneous`, `growing` |
| [NorInfluence](../../../Rule30/NorInfluence.lean) | `restart`, `influence`, `forever` |
