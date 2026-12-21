# Two programmable Epoch gates on one running register

Choose **any** Boolean function $f$ of two inputs and **any** Boolean
function $g$ of three inputs. A 27-cell program implements the two
gates in consecutive 24-tick commands. The first command changes $Y$
and leaves $Z$ untouched. The second reads the new $Y$ and the new
address to control $Z$. It leaves the computed $Y$ in place.

The [compiler](../../../Rule30/BobbinLogicTailPrimeEpochCascadeReturn.lean)
covers all 4,096 pairs of truth tables. The input sites for $A,B,Y,Z$
are four independent raw cells. The program uses no information
about which of the 16 input assignments is present.

## Installation and commands

Ray $r$ is site $t-r$ at tick $t$. Specify the following initial row
in increasing ray order. The eastern period is given separately in
increasing site order. All numeric words have their low bit first.

| Initial position | Contents |
|---|---|
| Sites 1, 2, … | Repetitions of `00010110110000101101` |
| Rays 0 through 13 | 15981 in 14 bits |
| Rays 14 and 15 | $A,B$ |
| Rays 16 through 42 | 27-bit program |
| Rays 43 and 44 | $Y,Z$ |
| Rays 45 and beyond | Any continuation, including zeros |

This is the [fixed physical layout](../../../Rule30/BobbinLogicTailPrimeEpochCascadeBoard.lean)
of the Epoch clock at the start of a full beat. There is no setup
delay. Write $i=A+2B$. On every beat the address increments modulo
four. The commands have the following joint effect.

| Tick | Address | Ray 43 | Ray 44 |
|---:|---:|---|---|
| 0 | $i$ | $Y$ | $Z$ |
| 24 | $j=(i+1)\bmod 4$ | $Y'=Y\oplus f_i$ | $Z$ |
| 48 | $(j+1)\bmod 4$ | $Y'$ | $Z\oplus g_{j+4Y'}$ |

Number each table by its output bits, with argument zero selecting
the least significant bit. The program number is $f+16g$. For example,
$f=8$ and $g=240$ compute $Y'=Y\oplus(A\land B)$ and then
$Z'=Z\oplus Y'$. For fixed $A,B$, varying $Y$ reverses both final
outputs in this example. The second read uses the register produced
by the first command.

The [kernel check](../../../Rule30/BobbinLogicTailPrimeEpochCascadeData.lean)
packs 4,096 programs into separate 31-bit lanes. Each includes the
address and the two operands. The [lane proof](../../../Rule30/BobbinLogicTailPrimeEpochStreamPack.lean)
checks that shifts never move information between lanes. For each
of the sixteen assignments the kernel compares both writes to the
[expected bit planes](../../../Rule30/BobbinLogicTailPrimeEpochCascadeMask.lean).
The [transfer to one running tape](../../../Rule30/BobbinLogicTailPrimeEpochCascadeRun.lean)
allows arbitrary higher cells in that tape.

## Return and reuse

For each program and initial address there is a power of two
$P\le 2^{29}$ such that the same address and program return every
$P$ beats. On each visit the pair of commands runs again on the
current $Y,Z$. This statement allows all intervening operations to
change the two operands.

For a finite nonempty payload starting on ray 43, let $d$ be the
last high index, counting from that ray as zero. On this very row
there are [higher register prefixes](../../../Rule30/BobbinLogicTailPrimeEpochCascadeLevels.lean)
of unbounded period. For any $k$ at most $d+48P2^k$ cells suffice
to distinguish exactly the visit numbers modulo $2^k$. This works
at the launch of each pair, at its first output, at its second
output and at any common offset in beats.

**One instance feeds both outputs back intact.** Take program 994,
so $f=2$, $g=62$, and the 27-bit program word is `0x24b8f28`.
Start at address 1. At tick 24 the cells contain $Y'=\neg Y,Z$.
At tick 48 they contain $Y',Z'=Z\oplus\neg Y'$. The 126 intervening
beats before tick 3,072 all run. At that next invocation the address
and program have returned and both values are exactly $Y',Z'$.
The [full-lap check](../../../Rule30/BobbinLogicTailPrimeEpochCascadeRepeat.lean)
and [iteration proof](../../../Rule30/BobbinLogicTailPrimeEpochCascadeLive.lean)
give this at every visit. Thus $Y+2Z$ cycles through all four values.

The two gates are freely selectable at initialization. An unbounded
sequence of independently selected operations is still missing.
The rays move east, and no stationary physical halt signal is supplied.

## Reproduction

~~~sh
make orbit_fast
c++ -std=c++17 -O3 research/bobbin/logic_return/epoch_cascade_search.cpp -o /tmp/epoch_cascade_search
/tmp/epoch_cascade_search > /tmp/epoch_cascade.txt
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_cascade --compare /tmp/epoch_cascade.txt --all --repeat
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_cascade
~~~

The [native search](epoch_cascade_search.cpp) uses the existing SIMD
kernel and visits candidate words in increasing numeric order when
read from ray 16 to 42 as a binary string. It takes the first witness
for each pair. The [physical replay](bobbin_logic_return_tail_prime_epoch_cascade.py)
compares the regenerated programs with Lean's table and checks all
65,536 assignments in disjoint full light cones. The last check
follows four laps of program 994 from each operand pair. All three
checks passed with AVX-512.
