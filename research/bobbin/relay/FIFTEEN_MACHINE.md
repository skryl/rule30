# A live control bit and an unbounded counter

One Rule 30 orbit runs a sequence of instructions. Each instruction
reads the current bit, chooses its replacement and changes a unary
counter by −1, 0 or +1. The replacement bit can affect **every later
instruction**. A decrement requires a positive counter.

There are six choices for each old bit and 36 instructions in all.
The program decides which instruction comes next by position. A
[separate reset instruction](RESET.md) can branch on the count by
clearing it. A [separate construction](TWIN.md)
keeps two independently adjustable counts. Branching on a zero test
while retaining both counts and generating an intrinsic halt signal
remain open.

## Run the example

From the repository root, run

```sh
python -m research.bobbin.relay.bobbin_relay_rail_machine 0+1= 1=0+ 0-1+ 1+1=
python -m unittest tests/python/bobbin/test_bobbin_relay_rail_machine.py
```

Read each four-character word in pairs. For example, `0-1+` decrements
when the old bit is zero and increments when it is one, preserving the bit.
The pair `1=` writes one and leaves the count alone.

| Step | Instruction just used | Start with bit 0, count 0 | Start with bit 1, count 0 |
| --- | --- | --- | --- |
| 0 | — | (0, 0) | (1, 0) |
| 1 | `0+1=` | (0, 1) | (1, 0) |
| 2 | `1=0+` | (1, 1) | (0, 1) |
| 3 | `0-1+` | (1, 2) | (0, 0) |
| 4 | `1+1=` | (1, 2) | (1, 1) |

Both runs have count one before the third instruction. Its two different
outcomes therefore come from the bit written by instruction two.
The initial rows differ at **one cell**, site −28. By tick two the changed
cell is at site −26 and carries the input bit. Lean proves that changing
just that generated cell would redirect the entire future to the other
run. Neither ordinary run makes an edit.

## What the instructions do

A ray numbered `i` follows physical sites `t − i` at tick `t`. A vertical
profile records successive carries of inverse scans at a cut between rays.
The [growth construction](GROWTH.md) supplies the pulse `020212121210212`
and the 14-trit marker `22210221020200`. State `(b,n)` consists of `n`
pulses, then the marker, then trit 2 for bit zero or trit 0 for bit one.

Each instruction occupies five blocks of 917 rays. Every block adds six
pulses. Four successive blocks flip the bit, so the original bit returns
after the fourth. Each of these can optionally add an extra pulse if the
bit entering that block is zero.

| Slot | Which original bit can trigger an extra pulse | Enable that test when |
| --- | --- | --- |
| 1 | 0 | The zero branch holds or increments |
| 2 | 1 | The one branch holds or increments |
| 3 | 0 | The zero branch increments |
| 4 | 1 | The one branch increments |
| 5 | Neither | Write 0, write 1, preserve or complement |

The five blocks add 30, 31 or 32 pulses. Moving the reference depth by 465
inverse scans spends 31 pulses in all three cases. Every complete incoming
pulse restores the future instruction blocks exactly. This makes the same
encoding work at arbitrary counter heights. A periodic schedule with a
finite prelude gives common ultimately periodic exteriors for both inputs.

## What the reader does

The [replay](bobbin_relay_rail_machine.py) compiles an initial prefix, runs
two forward ticks, then sweeps the raw row with parallel inverse scans.
The observer receives only the prefix and number of orders. It decodes
the trits without consulting the table choices or a reference interpreter.
The tests cover every instruction with each input bit, plus an independent
horizontal scan check of stock restoration and the final zero signal.

The exponential gaps between observations are skipped. Lean relates the
answer directly to a single raw cell. After `j` legal instructions let
`c = 44 + 4585j`. The sample with parameter `r` is at

```text
tick = 2 + 2^(c + 500) − (1 + 465j + r)
site = tick − (c − 1)
```

For `r = 1` this cell is high exactly at count zero. More generally the
first high as `r` ranges through `1, 16, 31, …` identifies the count.
At `r = 15n + 15` it is the complement of the stored bit. The observation
schedule depends on the step number and the final bit sample also depends
on the count. Reading these cells externally does not send a halt packet
or change which instruction comes next.

## Lean results

- [Compiler](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipCompile.lean)
  proves all table effects and the common five-block length.
- [Blocks](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipOp.lean)
  proves the physical transitions and pulse restoration.
- [Tables](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipTable.lean)
  proves the uniform debit and resulting signed step.
- [Tape](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipTape.lean)
  extends the transition to any legal finite prefix of an infinite program.
- [Initialization](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipStream.lean)
  proves the single-cell input, diagnostic intervention and periodic tails.
- [Physical observations](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipPhysical.lean)
  proves the raw samples on the untouched orbit and their time order
  across instructions.
