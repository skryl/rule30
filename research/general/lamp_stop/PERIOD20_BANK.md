# A two-bit counter and unbounded memory on one Rule 30 line

The [2,560-tick counter](PERIOD20_MEMORY.md) keeps decrementing modulo
four. Its initial count also selects which of two travelling pulses
reaches an unbounded [register](../ruler/README.md). A single physical
cell at each of the register's infinitely many storage locations
reports the XOR of the chosen bit and the current memory digit.

There is a second, input-independent schedule. At each prescribed
tile depth, changing one initial cell changes a physical write if
and only if the other count bit is high. Every such write recurs.

## Installation

Use moving coordinates. At tick $t$, site $j$ means the physical cell
$t+j$. Let $z,y$ be the high and low bits of the count, respectively.
Keep the long program on sites 18 and higher, with logical bit zero,
trigger enabled and $y$ at site 18. Put $z$ at 17. The 136 cells
from −119 through 16, read from the low bit of the appropriate numeral,
are as follows.

| High bit | Western strip |
| ---: | --- |
| 0 | `0x65ed15869adf98cea77c710fc710fc710` |
| 1 | `0x65ed5dbf022a29a30cb7910fc710fc710` |

Fill farther west with the 20-bit word `0xfc710`, least significant
bit first, aligned at −119. The eastern period is `01110` starting at
site 27 except at the trigger. Both exteriors have fixed phases.
The western strip depends on $z$ alone. Varying $y$ changes only one
initial cell. Each initial cell is a constant, a copy of one input or
its complement.

## Two parallel computations

Write $g=\neg(z\land y)$. At tick 20 the counter reports its value.
At tick 21 site 16 holds $g$. At tick 24, sites −19 through −4 spell
the register pulse for $g$. The pulses are `0000100011100001` for
one and `0110110010111001` for zero, in increasing site order. The
entire half-line to the west of −19 is then the original periodic
padding.

[Installation](../../../Rule30/Period20MemoryBank.lean) checks the
finite window and the [launch proof](../../../Rule30/Period20MemoryBankLaunch.lean)
covers the rest of the line by locality. The pulse and the result at
16 are parallel functions of the same inputs. The tick-21 site is
outside the past light cone of the tick-24 pulse.

[Return](../../../Rule30/Period20MemoryBankCycle.lean) uses the four
counter states, then extends the returning half-line by 36 cells.
Doubling the time suffices for each extra cell. A common multiple
with the twelve-tick padding period gives the return bound

$$P=3\cdot10,240\cdot2^{36}=2,111,062,325,329,920.$$

This need not be the least period. The controller visits the same
count at each of these returns. Between them it repeatedly processes
all four counts.

## An unbounded register

Recenter the launch at −19. At $24+P\,2^i$ take the nearest difference
from the initial padding to its west, numbering positions from zero.
Call that distance $d_i$. The [field theorem](../../../Rule30/Period20MemoryBankField.lean)
uses the original register's strictly increasing distances. The
installation is independent of $i$. Each input may have different
distances.

At $t=24+P\,2^i m$, the bit at $j=-20-d_i$ is its tick-24 value XOR
the parity of $m$. Thus comparing with the fixed initial padding
decodes the changing digit. A little later the very same moving site
directly displays $g$ XOR that digit. The delay is
$12\lfloor d_i/20\rfloor$ plus the [twenty-entry offset table](../../../Rule30/Ruler.lean)
called `xorWait`. The display occurs before the next visit to that
digit. These are theorems about one uninterrupted evolution.

## A changing digit controls the next write

Sample the joint read of digit $i$ on visits $m=0,1,2,\ldots$. Let
$X_m$ be the bit there and $Y_m$ the bit at the next digit's location
at that same tick. All these are raw moving cells. The
[carry theorem](../../../Rule30/Period20MemoryBankCarry.lean) gives

$$Y_{m+1}=Y_m\oplus X_m\oplus c_i,\qquad
 c_i=Y_0\oplus Y_1\oplus X_0.$$

The sign is constant for that pair of locations. On every even visit
$2m$, the value of $Y_{2m}$ is also available up to a fixed sign on
the next digit's own read schedule at visit $m+1$, strictly later.
The [survey proof](../../../Rule30/Period20MemoryBankSurvey.lean)
shows that every assignment to any $n$ consecutive taps occurs exactly
once in **every** block of $2^n$ visits to the first of those taps.
This includes all settings of the two operands and any finite number
of farther digits. Successive updates follow a fixed carry rule.

## Common writes for different inputs

For every $r,m\geq0$ set $u=P\,2^{20r}m$. At tick $u$, all four
installations have restored their own input from $-19-20r$ eastward.
At $t=u+24+12r$ the three moving sites beginning at $j=-9-20r$ contain
$1,\neg g,\neg g$. One tick later, site $j$ holds $g$ by Rule 30.
The [write proof](../../../Rule30/Period20MemoryBankDrive.lean)
uses the same position and time for every input. With $z$ fixed,
the entire incoming half-lines for the two runs differ at just site
18 at tick $u$. No cell is changed during the run.

The register contains generated data at unbounded depths. Each
synchronized launch nevertheless repeats the same choice of pulse.
A general machine would have to use changing memory to select new
instructions while retaining access to its other data.

## Replay

~~~sh
make orbit_fast
python3 -m research period20_memory 3 --tiles 8192
RULE30_PERIOD20_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_period20_memory
lake build Rule30.Period20MemoryBankDrive
~~~

The [tests](../../../tests/python/general/test_lamp_stop_period20_memory.py)
check the initial patch, marker, local NAND, padding, full pulse and
each subsequent tile write. With the wide option the native runner
checks 8,192 tiles for each input and eight local counter visits. The
large dyadic return times are covered by the proof.

### A shorter numerical return

Run the [second check](../../../tests/python/general/test_lamp_stop_period20_bank.py)
with `RULE30_BANK_LONG=1 python3 -m unittest tests.python.general.test_lamp_stop_period20_bank`.
The [packed runner](period20_bank.cpp) follows the 128 sites from −78 to
49. The moving rule uses only the current site and its two eastern
neighbors, so these sites require just two external bits per tick.
Both come directly from the fixed period-five background. Short runs
are checked against the full light cones.

All four programs returned from −19 eastward after 335,544,320 ticks.
Tripling this date aligns with the twelve-tick tile period. Using
$Q=1,006,632,960$ in place of the larger proof bound, the runner checked
every update up to tick 8,053,063,763. These are the nearest changed
distances from the launch at tick 24, measured again at
$24+Q$, $24+2Q$, $24+4Q$ and $24+8Q$.

| Initial count | First | Second | Third | Fourth |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 8 | 11 | 16 | 17 |
| 1 | 3 | 9 | 11 | 15 |
| 2 | 3 | 7 | 8 | 10 |
| 3 | 0 | 4 | 8 | 9 |

The replay checks the XOR, adjacent carries and finite assignments
on these shorter schedules. The infinite Lean results above use $P$.
