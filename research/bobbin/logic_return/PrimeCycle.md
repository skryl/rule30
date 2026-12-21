# Cycles of arbitrarily many suffix operations

Take **any nonempty finite Rule 30 patch between blank tails**. Put the
patch on rays zero through $d$, with its last high on ray $d$. Ray $r$
at tick $t$ is physical site $t-r$. No operations are supplied after
initialization.

For every $N=2,4,8,\ldots$ the
[alphabet theorem](../../../Rule30/BobbinLogicTailPrimeEpochCyclePatch.lean)
gives an $r\le d+N$ on this same orbit. The data begin on ray $r+1$.
Every $N+1$ ticks a different operation runs on these data, returning
to the first operation after $N$ commands. The register's output is
the next operation's input. Any two operations in the cycle fail to
commute as maps of a free data tape. There are arbitrarily large
operation sets on **one fixed row**. Changing $N$ changes the cut
and the clock used to describe the orbit.

The positions in each cycle have a prescribed order. A different
initial phase selects a cyclic shift of that order. The theorem does
not give an arbitrary instruction sequence or a universal machine.

## The controller

Compare the initial row with the east-moving frame at tick $N/2$.
The advancing left edge gives a difference at ray $d+N$, and there
are no differences east of ray zero. Choose the smallest differing
ray $r$.

1. On **every** tick the shift $N/2$ complements the bit on $r$ and
   preserves all earlier rays. In the moving frame each bit updates
   by XOR with a function of its two eastern neighbors. This preserves
   the first disagreement. The shift $N$ restores the entire prefix
   through $r$.
2. The [bit trace](../../../Rule30/BobbinLogicTailPrimeEpochCycleBits.lean)
   on $r$ has exact period $N$. A smaller period could be repeatedly
   halved together with the stated half-period until an odd period
   remained, which would equate opposite half-period values.
3. Each [boundary trit](../../../Rule30/BobbinLogicTailPrimeEpochCycleTrace.lean)
   entering the suffix includes this bit. If the bit is high the trit
   is 2. Otherwise the trit is the next bit to its east. The $N$
   possible starting phases have distinct boundary words of length
   $N+1$. Taking the extra tick after a full period advances the
   controller to its next phase.
4. The [faithfulness theorem](../../../Rule30/ComplexityHistory.lean)
   says distinct trit histories act differently on some common
   operand. All commands have the same positive length, so their
   concatenations have unique divisions into commands. Hence the
   [actions](../../../Rule30/BobbinLogicTailPrimeEpochCycle.lean)
   generate a free monoid as functions. In particular $AB$ and $BA$
   differ whenever $A$ and $B$ are different commands. This algebraic
   comparison does not assert that both orders occur on the cycle.

The rightmost difference argument is also used in
[carry registers](../../transit/front/README.md). The earlier
[one-cell listener](../../general/ray_listen/README.md) recovers
the phase from an evolving receiver. Here it is the action on the
entire suffix after a fixed command time that separates the phases.

## A literal selector and its next write

A [phase installation](../../../Rule30/BobbinLogicTailPrimeEpochCycleRun.lean)
uses the first $r+1$ rays of the seed at the selected phase and arbitrary
data thereafter. Phases $i$ and $i+N/2$ use **identical sites except
for the single initial cell at $-r$**. They have equal duration and can
use the same data. On the orbit, if the first data bit is low, the
next one immediately receives different writes in the two cases.

There is a second use of the selector at a distance. Write $D=N+1$ and
put $2D$ low bits, two arbitrary bits $a,b$, and any higher data after
the controller. Let $c$ be the initial bit on $r$. At tick $D$ the
three cells on rays $r+2D$ through $r+2D+2$ contain
$c,a,b\oplus a$. On the first tick of the **next** command, the
last one becomes

$$
 b\oplus(c\land\neg a).
$$

The [gate proof](../../../Rule30/BobbinLogicTailPrimeEpochCycleGate.lean)
follows the signal across the gap. Until tick $D$ the first operand
stays fixed and the second toggles by $a$ each tick. The last update
uses $a\lor c$, giving the displayed formula because $D$ is odd.
The gap supplies this one gate. The repeating suffix action makes no
assumption that the gap becomes blank again.

The [finite witnesses](../../../Rule30/BobbinLogicTailPrimeEpochCycleWitness.lean)
for two different phases need at most $2D$ data cells, with the rest
blank. For opposite ordering as functions, $4D$ data cells suffice.
The separating operand can depend on the phases being compared.

## The register above a controller

Let $R_k$ be the last controller ray for $N=2^{k+1}$. These rays
increase strictly. At the original $N+1$ tick spacing, observe the
$m$ digits on rays $R_{k+1},\ldots,R_{k+m}$ whenever phase $i$
returns. The [register proof](../../../Rule30/BobbinLogicTailPrimeEpochCycleCarry.lean)
shows that every word occurs exactly once in every $2^m$ successive
visits to phase $i$. The command at that phase maps these words
bijectively to the words at the next phase. To see why, at a fixed
phase digit $j$ counting from zero complements after $2^j$ visits.
So once the lower $j$ digits are specified, two choices of visit
remain modulo $2^{j+1}$ and they give opposite values of digit $j$.

The first higher digit follows a periodic sequence of hold and flip
commands with **least period $N$**. Some two phases half a cycle apart
make different requests. For any chosen high word, the original orbit
[visits both phases](../../../Rule30/BobbinLogicTailPrimeEpochCycleSelect.lean)
with that same high word and produces different first higher digits.
At these visits the controllers differ only on ray $R_k$. The raw
cells between selected high digits need not match.

## Using the computed digit

There is also a write to **independent adjacent raw cells**. Take
three consecutive payload bits $A,X,Y$ and call the two controller
bits immediately to their east $B,C$, with $B$ next to $A$. Put
$g=B\lor C$. Each tick in the moving frame gives

$$
 A'=A\oplus g,\quad X'=X\oplus(A\lor B),\quad Y'=Y\oplus(X\lor A).
$$

In particular the [two-tick law](../../../Rule30/BobbinLogicTailPrimeEpochCyclePort.lean)
for the actual orbit is

$$
 Y''=Y\oplus\big([A=X]\land(A\oplus A')\big).
$$

The input $X$ chooses a rising or falling transition of $A$. The
operand $Y$ is arbitrary. The same identities hold at command
spacing $D=8N+1$ ticks when the controller returns in $N$ ticks.
Each adjoining bit can at most double the return time, so after
$8N$ ticks the controller and these three bits have all returned.
The [sampling proof](../../../Rule30/BobbinLogicTailPrimeEpochCycleWait.lean)
uses this only for those bits. Deeper data still receives the full
$D$-tick operation. At either cut below the $N$ full operations are
[pairwise noncommuting as functions](../../../Rule30/BobbinLogicTailPrimeEpochCyclePacket.lean).
There is no assumption of a repeated data tape.

* **Put $B$ on ray $R_k$ with $k\ge1$.** At some phase $B$ holds
  for the first tick. Otherwise it would simply alternate with period
  two. Its opposite phase holds too. Thus $C=0$ initially and the
  initial $B=c$ is still $c$ at the next command. The two
  installations differ at precisely this bit. For arbitrary $A,Y$
  and $X=1$, the [first command](../../../Rule30/BobbinLogicTailPrimeEpochCycleProduct.lean)
  gives $(A\oplus c,\neg(A\lor c),\neg Y)$. The next two commands
  use those generated cells to give
  $Y'''=\neg Y\oplus(A\land c)$. There is no gap or intermediate
  edit.
* **Put $A$ on ray $R_{k+1}$.** The controller now ends on the
  preceding ray. On every initial payload, each full lap of $N$
  commands complements $A$. Some phase has $g=1$. Starting there,
  the new $A_N=\neg A_0$ controls
  $Y_{N+2}=Y_N\oplus[A_N=X_N]$. At this handoff $X_N,Y_N$ may
  independently take either value, by a bijective choice of the
  three initial payload cells. The [delivery proof](../../../Rule30/BobbinLogicTailPrimeEpochCycleTransfer.lean)
  inverts the three-bit steps. No further initial cell is constrained.

These cuts can coincide. Both take $O(d+N)$ cells of controller.
The controlled writes consume actual generated bits. The controller
strictly east of them evolves independently, so they do not give a
choice of the next controller phase.

## Example

With the fixed patch 185 (binary `10111001` from site −7 through site 0),
the exact replay gives the following cuts. No bits are changed between
levels.

| Commands | Last controller ray | Ticks per command |
|---:|---:|---:|
| 2 | 1 | 3 |
| 4 | 3 | 5 |
| 8 | 4 | 9 |
| 16 | 6 | 17 |
| 32 | 7 | 33 |
| 64 | 12 | 65 |
| 128 | 13 | 129 |

The [replay](bobbin_logic_return_tail_prime_epoch_cycle.py) samples
each physical boundary with the accelerated orbit runner, then checks
the full cycle against the actual register values. With `--all` it
also compares every pair of phases on a finite common operand and
checks the controlled write for all four operand pairs at every phase.
At level 5 there are 2,016 phase pairs. The operand for each comparison
is obtained by undoing the common trit prefix on zeros. This exposes
the first different trit at the outer edge of the remaining cone.

~~~sh
make orbit_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_cycle --level 5 --all
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_cycle
~~~

The [three-cell replay](bobbin_logic_return_tail_prime_epoch_cycle_port.py)
checks both the ordinary ticks and the paced commands on a single
orbit for each initialization. At level 3 on patch 185 both cuts end
on ray 6, the first high digit is on ray 7 and the packet duration
is 129 ticks. Phases 1 and 9 implement the literal gate. At phase
zero a full lap flips $A$ and preserves both $X$ and $Y$ in this
example. The accelerated replay checked all 128 starts and all 120
pairs of packets at this level.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_cycle_port --level 3 --all
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_cycle_port
~~~

The observation rays move with the right edge. There is no intrinsic
halt signal. Choosing a long prescribed sequence of operations on a
common growing register remains open.
