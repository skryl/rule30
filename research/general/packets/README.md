# Programming Rule 30 with packets

[Run the packet simulator](https://rule30.computer/#circuits?demo=packets) ·
[Inspect the command words](../../../docs/packets.json) ·
[Replay a program in Python](relay.py)

**A trit is a register that holds 0, 1 or 2.** Rule 30 can apply any of
the 27 possible functions of a trit, one after another. You can use this
to run any three-state deterministic finite automaton. The entire input
is present at tick zero. Each command returns a fresh register pattern
beside the next unread command, so the result becomes the next input.

## Try a divisibility test

[Run the test on binary `10010`](https://rule30.computer/#circuits?demo=packets&machine=trit&state=0&ops=swap01,swap12,swap12,swap01,swap12).

Read a binary number from left to right. If the remainder so far is
`r`, appending a bit `b` changes it to `(2*r + b) % 3`. For a zero this
exchanges states 1 and 2. For a one it exchanges 0 and 1. Translating
the input takes just one substitution per digit, independent of the
running remainder.

```sh
python3 -m research relay trit swap01 swap12 swap12 swap01 swap12
```

| Digits read | Last command | Tick | First register site | Remainder |
|---|---|---:|---:|---:|
| Empty | — | 0 | 0 | 0 |
| `1` | `swap01` | 216 | −110 | 1 |
| `10` | `swap12` | 432 | −220 | 2 |
| `100` | `swap12` | 648 | −330 | 1 |
| `1001` | `swap01` | 864 | −440 | 0 |
| `10010` | `swap12` | 1080 | −550 | 0 |

The last 16 cells read `0000100001001001`, the pattern for zero.
So 18 is divisible by three. Change just the last command to `swap01`
and the final remainder becomes 1. All the earlier reads stay the same.

## Four machines

Each row describes a separate set of compatible packets. Use commands
from one row throughout a run. The last column counts the different
functions on the starting state that programs can produce, including the
empty program.

| Machine | Register | Cells per packet | Ticks per packet | Site change | Functions |
|---|---|---:|---:|---:|---:|
| [`nand`](https://rule30.computer/#circuits?demo=packets&machine=nand) | 1 bit | 144 | 96 | −48 | 4 of 4 |
| [`bit`](https://rule30.computer/#circuits?demo=packets&machine=bit) | 1 bit | 244 | 156 | −88 | 4 of 4 |
| [`cycle`](https://rule30.computer/#circuits?demo=packets&machine=cycle) | 1 trit | 218 | 144 | −74 | 24 of 27 |
| [`trit`](https://rule30.computer/#circuits?demo=packets&machine=trit) | 1 trit | 326 | 216 | −110 | 27 of 27 |

The output columns below give the new register value for each possible
input. For example, `merge` sends both 0 and 2 to 1. Those two histories
can no longer be distinguished by a later command reading the trit.

| Machine | Command | From 0 | From 1 | From 2 | Effect |
|---|---|---:|---:|---:|---|
| `nand` | `0` | 1 | 1 | — | NAND with 0 |
| `nand` | `1` | 1 | 0 | — | NAND with 1 |
| `bit` | `hold` | 0 | 1 | — | Keep the bit |
| `bit` | `flip` | 1 | 0 | — | Invert the bit |
| `bit` | `set` | 1 | 1 | — | Write 1 |
| `bit` | `clear` | 0 | 0 | — | Write 0 |
| `cycle` | `inc` | 1 | 2 | 0 | Add one modulo three |
| `cycle` | `up` | 1 | 2 | 1 | Move one step toward 2, reversing at 2 |
| `cycle` | `down` | 1 | 0 | 1 | Move one step toward 0, reversing at 0 |
| `trit` | `swap01` | 1 | 0 | 2 | Exchange 0 and 1 |
| `trit` | `swap12` | 0 | 2 | 1 | Exchange 1 and 2 |
| `trit` | `merge` | 1 | 2 | 1 | Merge 0 and 2, send 1 to 2 |

```sh
python3 -m research relay nand 1 1 0 1 --initial 0
python3 -m research relay bit set flip hold clear
python3 -m research relay cycle inc inc inc --initial 2
python3 -m research relay trit swap01 swap12 merge --extra 2
```

## How the bits travel

Write each packet using two tiles, `A = 00001000111000` and
`B = 00001000111000111111`. For instance, `nand` command `1` is
`BAAABBAAA`. Three long and six short tiles give 144 cells.
[The table](../../../docs/packets.json) gives every packet and register pattern in
increasing site order.

Place the register at site 0 and the first packet immediately to its
left. Put the second packet to the left of the first. Only the order
of *whole packets* reverses.

```text
increasing site number →
… repeated packet | command 3 | command 2 | command 1 | register | zeros …
```

The simulator updates every cell by `left XOR (center OR right)`.
The incoming wire moves right one site per tick when sampled every
12 ticks. If a packet has width `W` and takes `T` ticks, its left edge
starts at `−W` and reaches `T−W` at the next read. That's where the
new register begins. The next packet is already alongside it.

### Recover the result

After `k` commands, sample tick `k*T` at site `j = k*(T−W)`. Offsets
start at zero. The register is guaranteed at these checkpoints. Between
reads, the green guide in the simulator interpolates its location.

* **Bit machines.** Read the single cell at `j+9` in the 11-cell register.
* **Trit machines.** Read `(cell[j+1], 1 − cell[j+12])` in the 16-cell
  register. Pairs `00`, `01`, `10` stand for 0, 1, 2 respectively.
  For the divisibility test, read sites −549 and −538 at tick 1080.

The player stops at the scheduled final read. Rule 30 keeps running.
Use `--extra k` to see the next `k` reads supplied by the repeating left
background. On `bit`, `hold` preserves the answer. On `trit`, the
background swaps 0 and 1, so every second read recovers the answer.
On `cycle`, `inc` returns to the answer every third read. On `nand`,
the next `0` writes 1 regardless of the answer.

## Compile a three-state automaton

For each input symbol, list its outputs on states 0, 1, 2. The compiler
starts from `(0, 1, 2)` and tries one more command on every entry.
Breadth-first search keeps the shortest program for each map. Two
programs reaching the same map have exactly the same possible continuations.

```python
from research.general.packets.relay import machines

m = machines()["trit"]
table = m.programs()
print(table[(1, 2, 0)])  # ('swap12', 'swap01')
assert len(table) == 27
assert max(map(len, table.values())) == 5
```

Concatenate the compiled commands in input order. Each symbol costs at
most five packets. The identity needs none. The bound is tight because
`(0, 1, 1)` needs five. The same compiled word works for every initial
state. Choose any set of accepting states and check membership at the
last read.

This machine has three possible register states and a read-only stream
of future commands. It can keep computing indefinitely on a periodic
stream, including counting modulo three. A construction for Turing
universality still needs a way for computed data to control future
computation with unbounded working memory.

## Why the next command still works

<details>
<summary>From finite checks to arbitrary programs in Lean</summary>

In coordinates moving right one site per tick, the update at index
`i` uses only `i`, `i+1`, and `i+2`. Two local checks suffice.

1. For each triple of packets, the first packet survives `T` ticks
   unchanged in these coordinates. The other two packets cover its
   entire region of dependence because `T ≤ W`.
2. For each pair of packets and each state, the nearer packet acts on
   the register. The farther packet survives intact beside the new
   register for **every** continuation to the right. Over three ticks
   only the last six known cells can be affected by the unknown exterior.
   Lean checks all 64 endings against all 64 continuations, then uses
   the resulting length bounds repeatedly.

[Packet.lean](../../../Rule30/Packet.lean) proves the local checks imply the
one-command invariant `Machine.Ready.next` and extends it by induction
in `Machine.Ready.run`. [PacketTables.lean](../../../Rule30/PacketTables.lean)
checks the four actual machines. At any checkpoint the theorem allows arbitrary
cells to the right of the register. Their evolution cannot change later register reads.

[PacketPrograms.lean](../../../Rule30/PacketPrograms.lean) proves the fixed
periodic backgrounds, the 27-function compiler, the five-command bound,
the two-cell trit readout at every input prefix and the final automaton
acceptance test. It also proves the shorter counter works for arbitrarily
many increments. The browser's 12-command limit only bounds the animation.

</details>

## Reproduce the search

```sh
python3 -m research relay
make wire_machine_fast
python3 -m research wire_machine_search trit
python3 -m research wire_machine_search all --backend scalar
lake build Rule30.PacketPrograms
```

[The discovery script](wire_machine_search.py) first looks for state
patterns that survive one `B` tile. At width 16 this gives eight
candidates. [The native runner](../../../native/wire_machine_fast.cpp) tests all 93,918
packets of width 326 against them. It selects AVX-512, AVX2 or scalar
code at runtime. Python independently verifies the recovered transitions
and the boundary with the unread wire. The search fixes the widths,
clock and desired functions in advance. It makes no claim of minimal
packet width or time.
