# Growing control words with simultaneous register returns

On **every finite nonempty patch between blank tails** there is a
sequence of registers with all the following properties together.

* Each register has n lower inputs in actual cells and a contiguous
  block of 4n+2 higher cells. Both n and the addresses grow without
  bound. Every register keeps executing indefinitely.
* The first bit of the block is toggled by a Boolean function of full
  degree n in the lower inputs. Even one particular tick of the
  operation has a control of full degree n. Every lower address can
  change the answer for suitable settings of the others.
* The new lower inputs and **every raw bit of the block** reappear
  together at the next load. Between write and reload, n successive
  choices can conditionally write either of two encoded records each.
  One record is literal and the other uses a two-cell parity.
* A changing sequence of answers from this register is the first
  input of the next. On the same orbit there are visits with the
  other measured inputs and old target fixed at which changing this
  incoming answer changes the next answer.
* A finite patch can supply all the initial operands of an arbitrary
  finite sequence of these choices on a chosen register. Every
  subsequent operation has an exact transition rule on this data.

[Physical theorem](../../../Rule30/ForwardRegister.lean) ·
[Growing sequence](../../../Rule30/ForwardRegisterGrowth.lean) ·
[Handoff](../../../Rule30/ForwardRegisterLink.lean) ·
[Two sweeps](../../../Rule30/ForwardRegisterSweep.lean) ·
[Replay](forward_register.py)

**The lower words are a recoded counter.** The higher block can be
read, rewritten and reloaded, but its contents cannot change that
counter. The two sweeps duplicate the same calculation. There is no
proof that one can choose which pair to revisit with a new command
or freely steer an unbounded sequence of memory operations.

## A small example

Take seed 6953, with the low bit at ray zero. At tick t the cell for
ray j is at site t−j. Two directly verified registers are

| Period | Lower inputs | Higher block | Write → load | Net toggle | Local control |
| ---: | --- | --- | --- | --- | --- |
| 8,192 | 46, 47 | 49 through 53 | 16 ticks | AND | OR at load |
| 32,768 | 49, 51 | 53 through 55 | 16 ticks | NOR | OR at load + 2 |

Writes occur at multiples of the period. The load 16 ticks later
starts the next operation. The first register gives the following
sequence, with raw words in order of increasing ray index.

| Visit | Loaded 46,47 | Loaded 49 | Written 49…53 | Enabled | Selected | Pair before → after |
| ---: | --- | ---: | --- | ---: | --- | --- |
| 0 | 00 | 0 | 00001 | 0 | Left | 11 → 11 |
| 1 | 10 | 0 | 00100 | 0 | Right | 01 → 01 |
| 2 | 01 | 0 | 00100 | 0 | Right | 01 → 01 |
| 3 | 11 | 0 | 10111 | 1 | Left | 10 → 00 |
| 4 | 00 | 1 | 10010 | 1 | Right | 00 → 01 |
| 5 | 10 | 1 | 10001 | 1 | Left | 11 → 01 |

The answers in column four are also the next loads of the raw
block. The last column is a two-tick computation beginning at the
write and repeated at the new load. Its result is a staggered sample.
The raw block can change across an entire operation.

## What has to return

In the moving coordinates Rule 30 is
`y'[j] = y[j] XOR (y[j−1] OR y[j−2])` with missing low cells zero.
At periods P = 2^(10+i) let s(i) be the first ray whose value differs
after P ticks. These first differences move strictly higher as i
increases and are unchanged by any time shift.

A register beginning at level i uses s(i) through s(i+n−1) as its
lower markers and starts its high block at u = s(i+n). At stride P
the lower word runs through all 2^n possible values. The whole prefix
strictly below u returns after 2^n strides. The bit at u complements
then. The proof uses the [carry laws](../quarter/README.md) and
[full-degree tests](../../transit/lag/README.md).

For each offset inside a stride, make a finite
[table](../../../Rule30/ForwardRegisterTable.lean) of the observed cells.
Use each possible lower phase and, independently, each W-bit high
block. Higher cells cannot affect the table. With B = (n+W)·2^(n+W)
bits in this table, there are at most 2^B tables. Sample at intervals
of q = 2n+3 ticks and start at a level i ≥ B+q. Two equal tables
must occur strictly within the stride. This gives a write time and
a later load time. The construction finds them by bounded search.

At either offset the observed cells agree with their counterparts
at the other, for every lower phase and every payload. In fact an
arbitrary replacement of all higher cells at the write gives that
same replacement back at the load through the full W-bit block.
The [proof](../../../Rule30/ForwardRegisterClock.lean) pulls the replacement
back through the earlier offset to use the table equality. No
backward execution is required in the running machine.

The rest of the stride is the operation. It is a bijection on the
high suffix once the lower setting is fixed. The first differing
high bit stays the first difference across the operation. This gives
a [closed transition](../../../Rule30/ForwardRegisterAction.lean) on every
chosen width. The full mixed derivative of the net toggle is one,
so by XOR linearity that also holds for the single physical OR at
[some tick](../../../Rule30/ForwardRegisterTick.lean) of the operation.
These two truth tables can differ. Any two input addresses admit
a signed AND after fixing the rest. Programming lower words uses
their unique phases and can change cells in the gaps between markers.

## Two traversals of the same data

Take consecutive bits X,A,B,C,D starting at the newly written u.
The enable is X OR A. The address is B XOR C. Decode the pair as
(D, D XOR B). Let B₁ be B one tick later and D₂ be D two ticks later.
Ordinary Rule 30 gives

```text
B₁ = B XOR (X OR A)
D₂ = D XOR ((X OR A) AND (B = C))
D₂ XOR B₁ = (D XOR B) XOR ((X OR A) AND (B ≠ C)).
```

When enabled, exactly the selected record changes. D₂ is already
the literal X of the next operation four rays higher and two ticks
later. These relations apply for every incoming row.

At time t after the write, rays at least u+2t and below u+W depend
only on the returning block. Hence **every sample in the traversal
reappears** at the same offset after reload. One can take the first
part of the traversal before reload and continue with the changed
left record after reload. The [compiler](../../../Rule30/ForwardRegisterProgram.lean)
can set the enable auxiliaries, addresses and both records freely
by fixing the four new cells at each stage in causal order. The
[readback theorem](../../../Rule30/ForwardRegisterReplay.lean) also gives
an immediate neighbor response and a single-site comparison for
each raw data bit.

## Connecting growing registers

Advance the level by precisely n, so the answer ray becomes the
next register's first input. Enlarge n when the next table bound
fits. Every fixed width is eventually exceeded. All timings and
addresses are fixed by the original finite patch.

For any fixed residue r modulo 2^n, take answers at visits
r + 2^n·(k+d), with d equal to 4 or 5 to align the polarity. These
answers alternate forever and equal the next register's first
input at visits k+8. The earlier answer and its reload both precede
that input. A separate comparison changing just that answer reverses
the input at the expected time. The [ordinary visits](../../../Rule30/ForwardRegisterVisit.lean)
that witness the changing output use legal phases. The single-site
comparison alone does not guarantee a legal phase at the receiver.

## Verification

The unbounded construction and register laws are Lean theorems.
The two small schedules above are finite checks using the same
return criterion. The native checker tests 160 phase and payload
settings, 256 handoffs with isolated comparisons and all 131,072
input words for four successive addressed writes.

```sh
make orbit_fast
python3 -m research forward_register --native
python3 -m unittest discover -s tests -p 'test_forward_register.py'
g++ -std=c++17 -O3 -march=native tests/native/forward_register_replay.cpp -o /tmp/register
/tmp/register
```
