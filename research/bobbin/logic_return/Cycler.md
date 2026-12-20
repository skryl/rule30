# A running five-way test that writes the next operand

One fixed setup handles **any finite instruction stream**. Each move
adds a digit to a running sum modulo five, initially zero. Each test
checks the current residue and, on a match, contributes its weight to
a separate natural number N. The original five-rule binary source
writes N as a population. It can then select an instruction by the low
digit of N and pass on its quotient, without a reset.

The stream is consumed. A new program has to be supplied in the setup.
The result does not give an indefinitely recurring instruction stream
or a physical Rule 30 alarm.

## Two branches of one program

Read a single digit as a move and `k:n` as a test of k with weight n.
Try the following two streams.

```text
3  3:4  4  2:1  1  3:1
3  3:4  4  2:1  2  3:1
```

The running sum goes through 3 and 2 and then becomes 3 or 4. Thus
the first two tests contribute 4+1 in both runs. The last contributes
one on the first stream and zero on the second. The two input words
use exactly the same setup.

| Last move | N | Initial bits with branch | Sweeps to selection | Commands | Cursor | Remaining high residues |
|---|---:|---:|---:|---:|---:|---|
| 1 | 6 | 61,716,180 | 90 | 10,345,238,873 | 0 | `3402` |
| 2 | 5 | 61,716,180 | 91 | 10,279,149,248 | 3 | `0212` |

Here `340` and `021` are arbitrary successor words used for illustration.
The final 2 in each case is the retained quotient 1. The
[replay](bobbin_logic_return_cycler.py) advances the five appendants
and displays both dates. The intermediate result never changes the
program being run. A sweep consumes exactly the bits present at its
start.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler 3 3:4 4 2:1 1 3:1
python -m research.bobbin.logic_return.bobbin_logic_return_cycler 3 3:4 4 2:1 1 3:1 --next
python -m research.bobbin.logic_return.bobbin_logic_return_cycler 3 3:4 4 2:1 2 3:1 --next
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler
lake build Rule30.BobbinLogicReturnCyclerLaunch
```

## Why the test works

Use the ordered high positions modulo five as the word. Only a high
at residue 3 advances the write cursor modulo five, and this high
has no descendants. Inserting d such highs therefore adds d on the
first sweep only. A test temporarily adds 2−k modulo five before
its samples and undoes that shift afterwards. At the end of the stream
a separate complement of each move restores the starting cursor.
The installer encodes each move and its complement separately and
never needs to compute any partial sum.

Each sample is five highs at residue 0. On its first sweep at cursor i
it becomes five copies of i. The two [phase certificates](../../../Rule30/BobbinLogicReturnCycler.lean)
have the following property on all five input values. The location
leaves **every cursor unchanged** in the entire following history, so
a single clock serves an arbitrary number of consecutive samples.

| Mode | Sweeps including the first | Output on i=2 | Output otherwise |
|---|---:|---|---|
| Charged | 54 | `223000` | empty |
| Plain | 67 | `2` | empty |

[Scan](../../../Rule30/BobbinLogicReturnCyclerScan.lean) concatenates
these facts for mixed streams. A move occupies 25 raw bits including
its complement. A test of weight n occupies 25(n+1) raw bits. The
[initial setup](../../../Rule30/BobbinLogicReturnCyclerLaunch.lean)
depends only on the mode and desired continuation. It makes the phases
follow from the ordinary source dynamics.

After 54 sweeps the charged mode leaves the desired control and N
copies of `223000`. At every entering cursor, `223000` and `300000`
have identical outputs and cursor effects. One sweep therefore gives
the same state as the corresponding [quotient instruction](Rebase.md).
For N=5n+b, with b either 0 or 1, `Cycler.select` proves that the
source reaches the chosen continuation followed by n twos. For
remainders 2, 3 and 4 the population theorem still holds, while this
particular branch contract has no specified result.

## Which instruction regenerates

A 36-high location is six copies of `222223`. In 105 sweeps it
advances the entering residue by one. It outputs one literal copy of
itself, **two copies when the entering residue is 1**. All other 104
cursor coordinates pass through unchanged. Five consecutive locations
therefore write six, and the extra location can write again.

This is [an exact local equation](../../../Rule30/BobbinLogicReturnCyclerBud.lean).
Each `222223` has the same one-sweep action as `300000` everywhere.
Apply the plain five-way test above and then the
[6× converter](../../../Rule30/BobbinLogicReturnRebaseScale.lean).
A hit now produces precisely `222223` six times. The six tests in a
location see all five possible entering residues plus one repetition.

One clock word runs k passes on a bank of 5^k n locations, with
n arbitrary. At the j-th checkpoint the bank consists of exactly
6^j 5^(k−j) n copies followed by no other data. Its left-hand clock
has k−j passes remaining. [The binary theorem](../../../Rule30/BobbinLogicReturnCyclerGrowth.lean)
checks every such checkpoint on the same orbit. The clock does not
use n. At the last checkpoint, any fixed chosen successor word
replaces the clock.

For n=1 and an empty successor, the replay gives the following counts.

| Passes supplied | Locations on successive passes | Initial bits | Commands | Final highs |
|---|---|---:|---:|---:|
| 1 | 5 → 6 | 924,165 | 126,616,734 | 216 |
| 2 | 25 → 30 → 36 | 4,138,985 | 2,424,186,319 | 1,296 |
| 3 | 125 → 150 → 180 → 216 | 15,337,765 | 14,745,379,824 | 7,776 |

```sh
lake build Rule30.BobbinLogicReturnCyclerGrowth
python -c 'from research.bobbin.logic_return.bobbin_logic_return_cycler import growth; r=growth(2); print(r[:3],len(r.state.ones))'
```

These are regenerated high positions modulo five. The literal binary
spacing of the highs can change. The phase driver has a preset number
of passes and is consumed. In addition, the next common pass as proved
here requires a bank size divisible by five. Even an unlimited supply
of the identical phases would eventually encounter a nonzero remainder
for any positive finite starting bank.

## Hold or double, with no divisibility requirement

A different register can write the input of its own next pass for **any**
initial count. Write S = `22222`, D = S`3` and G = D⁵S. Each letter here
is the residue of a high. [One pass](../../../Rule30/BobbinLogicReturnCyclerDoubler.lean)
takes 87 sweeps. Only the first of the 87 entering cursor positions
varies with address i.

* S emits G if i=4, or nothing otherwise. It preserves every cursor.
* D makes the same emission and increments the first address.
* D⁵ therefore emits G exactly once while restoring the address.
* G emits one G at addresses 0–3 and two Gs at address 4.

[The full binary run](../../../Rule30/BobbinLogicReturnCyclerDoublerRun.lean)
can supply any list of addresses to a single bank Gⁿ. The contents
reproduce themselves on each pass. Every 4 doubles the count. An
optional charged readout on the same orbit converts each surviving G
to one `223000`. The setup does not depend on n.

| Addresses | Initial G count | Initial bits | Sweeps | Commands | Final G count |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 656,435 | 87 | 68,730,094 | 1 |
| 4 | 1 | 656,410 | 87 | 68,741,559 | 2 |
| 44 | 1 | 2,871,840 | 174 | 1,092,908,134 | 4 |
| 414 | 1 | 7,359,395 | 261 | 5,197,933,609 | 4 |

## The preceding pass can issue a command

Fix the external sequence to **two identical passes at address 0**.
Insert `00` 1ˢ `000` on the left of Gⁿ and `00` 1ᵗ `000` on the
right. The count s may be arbitrarily large. The count t balances s
modulo five so that s+t is divisible by five.

The first pass [writes](../../../Rule30/BobbinLogicReturnCyclerDoublerPilot.lean)
D⁵⁺ˢ S and D⁵⁺ᵗ S in place of the two input words, keeping the
intervening bank. The second pass sees s modulo five when it reaches
the bank. The second word restores the original cursor. The result
is [a single G bank](../../../Rule30/BobbinLogicReturnCyclerDoublerControl.lean)
with count

```text
(s+t)/5 + n + 2 + (if s mod 5 = 4 then n+1 else 0).
```

For example (s,t)=(0,5) and (4,1) use identical outer clocks, the
same initial length of 2,876,405 bits and four Gs. At 174 sweeps
the outputs are seven and twelve Gs respectively. The actual command
counts are 1,093,666,414 and 1,093,723,989. No code chooses an address
between the passes.

```sh
lake build Rule30.BobbinLogicReturnCyclerDoublerControl
python -c 'from research.bobbin.logic_return.bobbin_logic_return_cycler import bank; r=bank("414"); print(r[:3],len(r.state.ones)//35)'
python -c 'from research.bobbin.logic_return.bobbin_logic_return_cycler import feedback; print([len(feedback(s,5-s,4).state.ones)//35 for s in (0,4)])'
```

The second pass consumes both command words. The bank can run again,
but this calculation does not replenish a new pair of balancing words
or the 87-sweep driver. All these equations concern the five-rule
source. They give no intrinsic Rule 30 alarm.

## A register that remembers the command order

A second 87-sweep pulse M is the phase history inside the pilot after
its first two highs. Use the same M on every pass. Write A = D⁵
and B = D⁴SD. A command consists of s copies of D before the whole
register and 5−s after it. The pairs around the register are written
on the preceding pass.

| Command | s | A writes | B writes | Prepend | Append |
|---|---:|---|---|---|---|
| 0 | 0 | AB | ABB | empty | AB |
| 1 | 2 | BA | BAA | A | B |

The [pass proof](../../../Rule30/BobbinLogicReturnCyclerMix.lean)
works at every length and in every letter order. A whole A or B
preserves all 87 cursor values at both addresses. The leading D copies
choose the address. The trailing copies return it to zero. The M pulse
first applies A → AB, B → ABB with no surrounding command to initialize
the register. The next pass reads the first command, if present.

For example, a single A becomes AB. Command 0 then makes ABABBAB.
Command 1 instead makes ABABAAB. Both have length seven, and the
respective counts (a,b) of A and B are (3,4) and (4,3).

Each 0 maps the counts to (a+b+1, a+2b+1). A 1 reverses those
coordinates. From any nonempty seed the initial pulse leaves b positive,
and every command preserves that property. Consequently the larger
coordinate identifies the last command, the difference recovers b, and
the smaller coordinate minus b+1 recovers a. Total population strictly
increases. [The archive theorem](../../../Rule30/BobbinLogicReturnCyclerMixCounts.lean)
proves distinct command histories always yield distinct final queue
registers from a fixed nonempty initial word. This includes histories
of unequal lengths. The observer's inverse calculation is mathematical.
The source has no corresponding full decoder here.

The [binary source](../../../Rule30/BobbinLogicReturnCyclerMixRun.lean)
can use one ordinary address-zero G pulse to convert the final register
to Gᵃ⁺²ᵇ. This single count can lose information. For the following two
inputs it still distinguishes the order. Both start with one A.

| Commands in order | Final (a,b) | G count | Initial bits including readout | Sweeps | Commands consumed |
|---|---|---:|---:|---:|---:|
| 01 | (12,8) | 28 | 23,780,185 | 348 | 50,342,902,169 |
| 10 | (8,11) | 30 | 23,780,160 | 348 | 50,342,923,644 |

```sh
lake build Rule30.BobbinLogicReturnCyclerMixCounts
python -c 'from research.bobbin.logic_return.bobbin_logic_return_cycler import mix; print([len(mix(c,readout=True).state.ones)//35 for c in ("01","10")])'
```

The Python compiler takes commands in chronological order. Lean's
`execute` lists the last command first because the last pair surrounds
all the others. One delayed pair is prepared at initialization per
command. Each side depends only on the bit and its date. No word
depends on the intermediate register. The setup still fixes how long
the repeated pulse runs.
