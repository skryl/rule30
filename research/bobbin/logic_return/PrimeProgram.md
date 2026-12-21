# Programming the growing Epoch register

There are two separate advances. A repeating controller can apply
different instructions to the same data on every visit. A finite
weighted input can also interrupt a repeating controller, transfer a
bit of its **current** operand to the tag and use that tag in the next
instruction. The interrupt reaches the register only once. The
repeating controller has a bounded program period.

Both experiments use ordinary Rule 30. At tick $t$, ray $n$ is site
$t-n$. A register whose first ray is $n$ has raw cells $A,B,C,D,\ldots$
on rays $n,n+1,n+2,n+3,\ldots$. The operands in the results below are
actual cells on the same orbit as their controller. An external reader
can sample them on these moving rays. No stationary halt signal is
claimed.

A separate [two-gate compiler](PrimeCascade.md) implements all 4,096
pairs of a two-input write and a three-input write. It recovers both
outputs at the next invocation in a particular recurring example.

## Selecting instructions

The eastern supply for all repeating controllers is the fixed
period-20 background in phase four. Every 12 ticks it supplies the
chronological trit word $Q=$ `200212201220`. One instruction takes 24
ticks. The initial register can be any western tape. Taking finite
data followed by zeros gives a finite initialization between fixed
periodic backgrounds.

Here are the choices of initial controller. All rotations of an
instruction sequence are allowed. Within each row of the table, every
program has the same width and the same starting tick.

| Slots | Controller rays | Choices | Guaranteed action per visit |
|---:|---:|---:|---|
| 2 | 168 | 64 | Any ordered pair of eight affine instructions, preserving the tag |
| 4 | 168 | 16 | Any four instructions from a noncommuting pair, preserving the tag |
| 8 | 168 | 256 | Any eight instructions from a second noncommuting pair |
| 16 | 28 | 65,536 | Any sixteen hold or flip instructions on $A$ |

The [168-ray compiler](../../../Rule30/BobbinLogicTailPrimeEpochProgramCode.lean)
stores the instructions low slot first. It certifies both the exact
next controller and the complete truth table on the first three
register bits for each of the 336 initial programs. The
[execution theorem](../../../Rule30/BobbinLogicTailPrimeEpochProgramRun.lean)
iterates this calculation on arbitrary data. No controller cell is
reset between visits.

Number the eight possible instructions by $i=0,\ldots,7$, with bit 0
least significant. Their actions are

$$
 A'=A\oplus i_0,\qquad B'=B\oplus i_1\oplus(A\land i_2).
$$

For two and four slots $c=A\oplus B\oplus C$ is preserved. Put
$U=B\oplus C$ and $V=\neg C$, the two low digits of the Epoch quotient.

* In four slots a zero selects instruction 3 and flips $U$. A one
  selects instruction 6 and flips $V$ exactly when $U=c$. Each leaves
  the other digit alone. Thus a bit in the incoming data controls a
  later physical operation.
* In eight slots the instructions are 5 and 6. Interchanging them
  changes $B$ and preserves $A$ after the pair, for either ordering
  and every incoming pair. Tag preservation is not required here.

The [16-slot compiler](../../../Rule30/BobbinLogicTailPrimeEpochStreamCompiler.lean)
specifies the first register bit only. The
[certificate](../../../Rule30/BobbinLogicTailPrimeEpochStreamLatch.lean)
uses 4,116 representatives of the cyclic classes of binary words.
The Lean kernel runs all controllers for 384 ticks in
[independent lanes](../../../Rule30/BobbinLogicTailPrimeEpochStreamPack.lean)
and checks [coverage by rotation](../../../Rule30/BobbinLogicTailPrimeEpochStreamCover.lean).
For a requested program $w$, the chosen controller gives

$$
 \operatorname{run}(24(j+1),24(j+1)-28)
 =
 \operatorname{run}(24j,24j-28)\oplus w_{j\bmod 16}
$$

for every $j$. In particular an odd number of flips changes $A$ after
one controller cycle. The search uses parity of the open trits on each
successive ray. Odd parity rules out a return of that ray after 384
ticks. Even parity permits both complementary choices of its initial
bit. The kernel checks the successful witnesses directly.

### Unbounded capacity on each programmed row

The [common argument](../../../Rule30/BobbinLogicTailPrimeEpochLayers.lean)
applies to **any** returning prefix on this supply. Let $P=12k>0$ be
a return time of the prefix and let the data be finite, with last high
cell at register index $d$. For every $j$ there is an
$n\le d+2P\,2^j$ such that

1. register ray $n$ is complemented by the time shift $P\,2^j$ at every
   tick, and
2. the first $n+1$ register cells at times $Pi+t$ and $Pi'+t$ agree
   exactly when $i=i'\pmod{2^{j+1}}$, for any common offset $t$.

The first disagreement persists because each raw ray updates by XOR
with a function of earlier rays. The advancing outer high supplies
new disagreements farther west. These are simultaneous statements
about one fixed row. For the programmed rows we can take $P=192$ for
168 rays and $P=384$ for 28 rays. The
[168-ray transport theorem](../../../Rule30/BobbinLogicTailPrimeEpochProgramLayers.lean)
also preserves all existing Epoch prefix distinctions under each
common program and elapsed time. This gives a growing register behind
the programmed operations. There is no general procedure here for
selecting instructions on arbitrary high digits.

## A smaller controller with a visible order bit

Two [17-ray words](../../../Rule30/BobbinLogicTailPrimeEpochTurn.lean),
7132 and 23516, differ only on ray 14. The initial value $b$ of this
ray chooses which instruction runs first. Every 24 ticks the same ray
toggles and the other sixteen return. Write the encoded first four
register cells as $(c,u)$, with $c$ the tag and $u$ a quotient modulo
eight. Its digits are $U,V,D\oplus U$, low digit first. The
[alternating instructions](../../../Rule30/BobbinLogicTailPrimeEpochTurnAction.lean)
preserve $c$ and act on $u$ as follows.

| Phase | $c=0$ | $c=1$ |
|---|---|---|
| 0 | $4-u$ | $6+3u$ |
| 1 | $u-1$ | $u+5$ |

At tick 48 the result for initial phase one exceeds the result for
initial phase zero by two modulo eight. This always complements raw
cell $C$. The order also affects **later** cells. With incoming
$u=4$ and arbitrary fifth bit $p$, the [fifth
cell](../../../Rule30/BobbinLogicTailPrimeEpochTurnGate.lean) is
$p\oplus(c\lor b)$ at tick $384j+48$ and
$p\oplus(c\land\neg b)$ one tick later. With the fifth through eighth
cells initially low, the seventh and eighth both give $\neg(c\lor b)$
at ticks $768j+48$.

## Interrupting the alternating execution

For the [weighted input](../../../Rule30/SelectorWeightedFinite.lean),
write $k$ for the weighted sum of its input bits. Double all the
physical weights, so that the front delivers $2k$ copies of $Q$ and
a fence. A [116-ray passive field](../../../Rule30/BobbinLogicTailPrimeEpochSplice.lean)
with tile indices 1, 4, 1, 0 precedes the 17-ray controller.
The field supplies six overhead pulses, accounted for by prewinding
the cells once at initialization.

After $k$ whole instructions the incoming fence changes what the
controller sends next. If $T_0$ and $n_0$ are the weighted stage's
tick and cut for the doubled weights, the change starts at
$T=T_0+72+24k$ on ray $n=n_0+133$. The phase there is
$p=b\oplus(k\bmod 2)$. In this paragraph $(c,u)$ always denotes
the **current** register value after those $k$ visits.

1. At $T+24$ the tag becomes $d=\neg u_p$. The first instruction also
   produces a new quotient $v$, given by the explicit
   [operand map](../../../Rule30/BobbinLogicTailPrimeEpochSpliceGate.lean).
2. At $T+26$, cell $C$ is $u_p$. On the next tick the fifth cell
   changes exactly when $\neg(d\land v_2)$.
3. At $T+48$ the second instruction has preserved $d$ and updated
   $v$. In phase zero it toggles digit 2 exactly when $v\bmod 4=3d$.
   In phase one it toggles digit 1 exactly when $v_0=d$. No other
   digit of $v$ is changed. In the pre-transfer coordinates, the
   condition for a change in either case is
   $(u_0=c)\land(p\lor(u_1=c))$.
4. At $T+50$, cell $C$ again gives $u_p$.

The [finite-board theorem](../../../Rule30/BobbinLogicTailPrimeEpochSpliceBoard.lean)
runs all of this on a single row with blank tails. Its input sites
and the controller layout are fixed independently of the input bits.
For initial $(c,u)=(0,4)$, both instructions together retain
[exact count classes](../../../Rule30/BobbinLogicTailPrimeEpochSpliceDial.lean).
For each $j$, a common width $m\le 4+96\,2^{j+1}$ distinguishes the
weighted sums precisely modulo $2^{j+3}$ at their respective $T+48$.
The release date is input-dependent. In particular this is neither
a fixed-date complexity reduction nor a test for a permanent halt.

### A second connection directly to the Epoch count

With undoubled weights, let the total be $2i+b$. A
[76-ray field](../../../Rule30/BobbinLogicTailPrimeEpochResume.lean)
with tile indices 4, 0 and four overhead pulses precedes the
14-ray half-epoch plate. The undoubled cut and tick give
$n=n_0+90$, $T=T_0+63+24i$. For cleared low data cells the head at
$T$ represents $c=b$, $u=i\bmod 8$. The next 24-tick instruction
keeps $c$. It computes $u+2c-1$ for $b=0$ or $2c-u$ for $b=1$,
then adds four if the **old** $u\bmod 4=3-c$, all modulo eight.
At $T+26$ cell $C$ is $\neg c$. The next tick toggles the fifth cell
if $\neg c\lor (u_1=u_2)$. The
[board result](../../../Rule30/BobbinLogicTailPrimeEpochResumeBoard.lean)
also transports the count classes through the command and the two
shared ticks. Separate
[one-bit diagnostics](../../../Rule30/BobbinLogicTailPrimeEpochResumeEdit.lean)
compare alternative states to check tag dependence. They are not
steps in the simulated computation.

## Replay

From the repository root, with the accelerated orbit sampler built,
run the following commands. The last one regenerates the entire
16-slot table, compares it with Lean's packed certificate and checks
two cycles of each cyclic representative on a physical row.

~~~sh
make orbit_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_resume
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_turn
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_splice
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_program --all
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_stream --enumerate --all
~~~

These results leave two distinct tasks. The periodic program must be
extended to schedules of unbounded length or replaced by an internal
instruction selector. The one-time transfer must be made recurrent
while preserving the data. Neither the finite program library nor
the unbounded periods alone give universality.
