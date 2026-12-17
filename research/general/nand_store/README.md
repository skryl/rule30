# A NAND store that reads a changed command again

[Compare the second pass](https://rule30.computer/#circuits?demo=storage&mode=store&word=11111%2F2&flip=1&t=8198)

Start with four sites `110a` at positions −3 through 0 and blank cells
elsewhere. Every three ticks a new command site supplies a 1. The first
gate takes the NAND of a and its command, the next gate uses that result,
and so on. One orbit visits arbitrarily many addresses. Each finite prefix
of the commands and its complete sequence of gates appears again infinitely
often, shifted to the right.

In a diagnostic copy, change one command cell **at the moment the gate
uses it**. At the next return the same address supplies the new value.
All other commands have their original values. The initial operand and
all updated results are present too. Repeat the procedure for any number
of commands, in any order, with an arbitrary number of intervening passes.

The ordinary orbit accepts any preset finite command word with no edits.
A store of m commands needs at most 6m + 1 cells between two blank tails.
The operand a occupies a single site, separate from the entire command
encoding.

## Try it

```sh
python3 -m research nand_store 11111 --write 2 0 --replay
python3 -m research nand_store 11111 --write 2 0 --write 4 0 --replay
python3 -m research nand_store 11011
```

The first example changes the cell at site −8 on tick 6. The second
example makes the additional change on a later pass. In the first and
third examples, respectively, the restored and freshly encoded strips
are identical. The gate results at each pass are as follows.

| Address | Tick in pass | Command site | Original result | After changing address 2 | After changing 2 and 4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | −2 | 0 | 0 | 0 |
| 1 | 3 | −5 | 1 | 1 | 1 |
| 2 | 6 | −8 | 0 | 1 | 1 |
| 3 | 9 | −11 | 1 | 0 | 0 |
| 4 | 12 | −14 | 0 | 1 | 1 |

The result appears three ticks after the displayed command tick, one
site left of the command. Add the elapsed time before the current pass
to the site numbers. In these examples the periods of the two edited
strips are 8,192 and 16,384. The uniform sufficient period is 2³⁰.

With `--replay`, the program steps through a shared return of the edited
and unedited strips. It searches for periods through 2²⁰ ticks. Without
that option it skips whole periods by running the reversible strip update
backward from the edited state for the elapsed part of the pass.

## The physical gate

Let X(j,t) be the bit at physical site j + t on tick t. Its evolution is

    X(j,t+1) = X(j,t) XOR (X(j+1,t) OR X(j+2,t)).

Command i is sampled at tick 3i. Define u = −6i. The seven cells ending
at u, read in order from u − 6 to u, are

    0 0 0 1 b 0 a

where b is this command and a is the incoming operand. Three ticks
later u − 6 contains NAND(a,b), exactly the incoming operand of gate
i + 1. At the first pass of the four-cell seed, the fresh commands are
all 1 and the incoming operand alternates.

A launch of m gates uses the strip −6m through 0 in this moving frame.
Everything to its right stays blank. Site 0 is constant. Each time we
add one more site to the left of a periodic strip, the new bit either
returns after the same period or flips and needs two periods. Thus the
whole strip returns after P = 2^(6m) ticks.

## Why a one-site write changes just one command

Set site u − 2 in the moving frame to the desired command bit at tick
3i. The initial operand and earlier gates are to its right. They cannot
be affected. The 1 immediately to its left prevents the difference from
moving left at full speed. A second tick also protects the neighboring
spacer. All six setup cells of every later gate are therefore unchanged
when it is reached. The seventh cell carries the new computation.

After P − 3i more ticks, begin a fresh pass. At its tick 3i the entire
edited strip has returned to the edited state by periodicity. The
earlier gate windows are intact by the rightward bound. All the later
windows now follow from the protected setup cells and the NAND update.
This proves a complete new launch, including the conditions for another
one-site edit.

The physical command at a gate is one cell. Changing it during use can
alter many cells in the **restored initial encoding**. That encoding is
unique on the active strip. If two valid strips were different, their
rightmost disagreement would persist at its moving coordinate until
the gate covering it. Both strips have to supply the same seven-cell
word there.

The Python compiler exploits this uniqueness. It solves six setup bits
per gate from right to left using the triangular update, then inserts
the starting operand. The proof constructs the row from returns and
truncates unused sites. The two procedures give the same strip whenever
the setup equations hold.

## A second test with two independent writes

A separate construction uses [longer pulse stages](../pulses/README.md). Each
stage contains its own target and any number of independent raw inhibit
bits. At a computed result, replacing exactly that cell by z has the
same effect on the whole active strip as changing the corresponding
stored target. This holds on the current pass and any later pass.

A second write can simultaneously set the inhibit bit of a later gate
to the complement of d. After any chosen number of intervening relay
stages the receiving gate reports NAND(d,z). The two changes survive
all later passes, including every other program and operand cell needed
for another write. The pulse-stage spacing can be extremely large.

## Proofs and scope

| Lean file | Main result |
| --- | --- |
| [NandStore](../../../Rule30/NandStore.lean) | `launch`, `advancing`, `Ready.again` and the seven-cell gate |
| [NandRewrite](../../../Rule30/NandRewrite.lean) | `Ready.write`, `Ready.replay` and `Ready.edits` for arbitrary finite edit histories |
| [NandLoad](../../../Rule30/NandLoad.lean) | `encoded`, `separate`, `ordinary`, `Ready.unique` and `restored_code` |
| [Writeback](../../../Rule30/Writeback.lean) | Computed pulse results at independent addresses with `restored` and `downstream` |
| [WritePair](../../../Rule30/WritePair.lean) | `two_writes`, `two_returns` and `nand_after` with two independently set cells |

```sh
lake build Rule30.NandLoad Rule30.WritePair
python3 -m unittest discover -s tests -p test_nand_store.py -v
```

Any chosen finite capacity works. The clock for rereading a prefix
depends on its size. Changes to commands in the intervention theorems
are diagnostic actions in copies of the run. A mechanism for an
earlier computed result to choose such a change autonomously, while
preserving the returned interface, remains open.
