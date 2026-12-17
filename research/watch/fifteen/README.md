# An AND changes the speed of a counter

At tick 27 a cell holds the AND of two input cells. Its value
determines how fast Rule 30 removes blocks from an arbitrarily long
counter. A common receiver reads the new count and supplies the
result to a following NAND. The slower branch also has its own
control bit, which can change many times in a single run.

Every example watches for 01 at sites 0 and 1 on every tick.

```sh
python3 -m research watch_fifteen 10 --bits 0 1 --ops '1?'
python3 -m research watch_fifteen 10 --bits 1 1 --ops '1?'
python3 -m research watch_fifteen 10 --bits 0 1 --ops '1?' --change
python3 -m research watch_fifteen 13 --bits 0 1 --autonomous
python3 -m research watch_fifteen 13 --bits 0 1 --autonomous --last
```

## Two speeds and one receiver

The fifteen-cell block has value 16332 written low bit first, starting
at site 1. Place $d$ blocks, then the word

    1 | a << 1 | b << 2 | extra << 256

Here $a,b$ are the input bits and `extra` is any nonnegative integer.
All other sites to the right are zero. The marker is a physical 1
even for input 00.

Take $d\ge 7$. Use the [period-155 left background](../program/README.md)
and these commands, which are independent of the inputs.

    (2, 3, 0, 0) * (4*d) + (6, 1, 2, 0, 0, 1, 5, 3, 3) + assemble(ops)

The initial four-command group generates 011011100 at site 0. The
receiver lasts 30 ticks. For counts divisible by five, the proof also
gives a common phase of the infinite tail in absolute coordinates.

| Tick | Cells or count |
| --- | --- |
| 0 | Sites $15d+2,15d+3$ hold $a,b$ |
| 27 | Site $15d-7$ holds $q=a\land b$ |
| $36d$ | No blocks if $q=1$. At least $\lfloor(3d-2)/7\rfloor$ blocks if $q=0$ |
| $36d+30$ | Site 2 holds $q$. A following NAND reads its other operand at site −5 |
| $36d+130$ | If that instruction was NAND, site 2 holds its answer |

The next commands can include further NAND writes, clears and tests
as described in [Watch Store](../store/README.md). The exact first
report or permanent silence is proved for all continuations.

For 10 blocks the two operands are at sites 152 and 153. Tick 27
writes the AND at 143. At tick 360 input 01 has four blocks and
input 11 has none. With `1?`, the following NAND complements the
result at tick 490. Input 01 first reports at 491. Input 11 stays
silent forever.

For every input pair, changing only the computed AND cell at tick 27
reverses the count decision and the received bit. With just the
final test it reverses first report versus permanent silence. All
intervention examples compare a second evolution against the
ordinary unedited one.

## Changing the next delay on the same orbit

For the autonomous version, the left half-line repeats
`000110011111111` indexed by site modulo 15. It generates the same
nine ticks indefinitely until the first report. There is no receiver
or program. The same right word works for all $d\ge 4$.

The first four crossings take 144 ticks if the AND is one and 252 if
it is zero. With a one, each subsequent crossing takes 36 ticks
and the first report is at $36d+8$.

With a zero, count the complete blocks again at tick 252 and at every
return. For $k$ remaining blocks, read three cells.

| Name | Site |
| --- | --- |
| Marker $q$ | $15k+1$ |
| Control $A$ | $15k+14$ |
| Control $B$ | $15k+19$ |

If $k>0$ the new count is $k-1$ after nine ticks. The next marker
is $q'=q\mathbin{\mathrm{XOR}}(A\land\neg B)$. It is read fifteen
cells farther left at the following return.

| Condition | Ticks to next return |
| --- | --- |
| $A=0$ or $B=1$ | 63 |
| $A=1, B=0, q=1$ | 45 |
| $A=1, B=0, q=0$ | 81 |

The newly written marker is an operand of the next update. When no
blocks remain, a one reports immediately and a zero reports after
seven ticks. For example the slow 13-block run visits counts
$9,8,7,6,5,4,3,2,1,0$ at ticks
$252,315,360,423,486,549,612,675,738,819$. A one becomes zero at
360. A zero becomes one at 819 and reports then.

The slower control sequence has eleven phases. Each complete cycle
consumes eleven blocks and takes 693 ticks. For $d=13+11n$ and
any input with zero AND, changing site 29 alone at $738+693n$
changes control $A$ on the last update. It gives the first report
at $808+693n$ instead of $819+693n$. With additional blocks available,
the same intervention leaves one fewer block 72 ticks after the
change. A different single-cell change in phase 7, at $15k+4$,
switches to the faster family for all remaining crossings.

## Verification

Import `Rule30.WatchFifteenCode`. The names below are relative to
`Rule30.Watched.Control.Fifteen`.

* [WatchFifteen](../../../Rule30/WatchFifteen.lean) and
  [WatchFifteenBlock](../../../Rule30/WatchFifteenBlock.lean) prove the wall,
  the transparent block identity and full-row simulation.
* [Cover](../../../Rule30/WatchFifteenCover.lean) checks unions of low-bit
  prefixes against arbitrary unknown upper data. [Cycle](../../../Rule30/WatchFifteenCycle.lean)
  gives the 693 checked transitions. Run `python3 -m research watch_fifteen_cert`
  to regenerate and compare the certificates. Lean checks every
  transition without using the Python program.
* [Control](../../../Rule30/WatchFifteenControl.lean), [Run](../../../Rule30/WatchFifteenRun.lean)
  and [Sites](../../../Rule30/WatchFifteenSites.lean) prove `Word.update`,
  `Word.recurs` and `Word.report` for all counts.
  [Speed](../../../Rule30/WatchFifteenSpeed.lean) and [Bit](../../../Rule30/WatchFifteenBit.lean)
  prove the two interventions in phase 7.
* [Read](../../../Rule30/WatchFifteenRead.lean), [Gate](../../../Rule30/WatchFifteenGate.lean)
  and [Branch](../../../Rule30/WatchFifteenBranch.lean) prove the control
  and count distinction, including `Gate.Data.control`.
  [Program](../../../Rule30/WatchFifteenProgram.lean) proves `Gate.Data.use`,
  `Gate.Data.schedule` and `Gate.Data.decisive`.
* [Alarm](../../../Rule30/WatchFifteenAlarm.lean) proves `Gate.Data.report`
  and `Gate.Data.last`. [Code](../../../Rule30/WatchFifteenCode.lean) gives
  the encodings for both backgrounds.
  [watch_fifteen.py](watch_fifteen.py) compares every relevant cell
  and tick of the physical evolution with the boundary calculation.

The initial AND selects a speed once. Subsequent changes in the slow
branch follow a fixed eleven-phase cycle. Its variable delays sum to
a constant over the cycle, and each visit consumes one block. The
construction still needs a way to change the program repeatedly
using growing memory to reach a universality proof.
