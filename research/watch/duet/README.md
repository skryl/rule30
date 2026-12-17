# Two live registers with all 256 updates

Rule 30 can write **any two Boolean functions of the same two previous
bits** into a reusable physical pair. A later instruction takes both
outputs as inputs. There are two ways to run a program.

* A finite list of updates can end in a stationary 01 test or a further
  [accumulator program](../store/README.md). The two periodic tails are fixed
  for all programs and inputs.
* A fixed list can repeat indefinitely on one orbit. Its left tail is
  eventually periodic, with a period that can depend on the list. The
  two register sites move left. The number of replayed rounds has no
  effect on the encoding.

## Examples

```sh
python3 -m research watch_duet --gates 8 6 --initial 3 --ops '1?'
python3 -m research watch_duet 1302 1013 2130 --initial 2 --accept 0x2
python3 -m research watch_duet 1302 --initial 2 --rounds 6
python3 -m research watch_duet 1302 --initial 2 --rounds 6 --change 4
```

Call the low and high registers q and r. The state number is q + 2r.
A four-digit table lists the new state for old states 0, 1, 2 and 3.
Alternatively `--gates g h` gives the two truth tables with entry
q + 2r in each.

The first command writes AND into the low register and XOR into the
high register. Starting from two ones, the state becomes 1. A stationary
NAND with one then clears the low bit. The detector remains silent forever.

The second runs three tables from state 2. Here is the entire state
sequence, including a final map testing membership in state 1.

| Tick | Low site | High site | State |
|---:|---:|---:|---:|
| 150 | 21892 | 21924 | 2 |
| 940 | 21616 | 21648 | 0 |
| 1164 | 21544 | 21576 | 1 |
| 1924 | 21280 | 21312 | 1 |
| 2626 | 21052 | 21084 | 1 |

Site 2 holds one at tick 55276. The **first** 01 at sites 0 and 1 is at
tick 55277. Any four-state automaton can use one such table per symbol
and an acceptance mask. The table for each input symbol is compiled
without knowing the current state.

## The infinite feedback loop

Table 1302 writes `q' = NOT r` and `r' = q`. Starting with q = 0 and
r = 1, the states repeat 2, 0, 1, 3 forever. In the third example only
sites 62 and 85 vary with the input bits. At every tick `150 + 790n`,
sites `4 − 276n` and `36 − 276n` hold q and r. Each round feeds the
new registers directly into the next round.

The fourth command changes one cell in a diagnostic copy. At round 4,
tick 3310, it changes the high register at site −1068. The discrepancy
moves to the low register one round later, to the high register on the
following round, and continues alternating forever. The theorem covers
all visits numbered 4n.

The same update can drive a stationary alarm. The next pair of commands
starts directly in the register form for state 2.

```sh
python3 -m research watch_duet 1302 --packed --initial 2
python3 -m research watch_duet 1302 --packed --initial 2 --change 0
```

The initial low register at site 6640 is zero. The high register at
6672 is one. The normal run writes state 0 at tick 790 and stays silent
forever. Changing only site 6672 writes state 1 at tick 790 and gives
the first report at tick 16721. In both cases the first 30-tick
operation has already returned a legal register pair, which the two
remaining operations consume.

## Code and geometry

The ordinary input is a word beginning at the site immediately right
of the moving origin, low bit first.

```text
0x995 + 2q + 2^24 r + 2^132 extra
```

Every nonnegative extra word works. Five twelve-cell crossings encode
the pair in one of four 42-bit prefixes. The low and high registers
are at offsets 3 and 35 within the prefix. All higher bits are
unrestricted. Starting with `--packed` uses one of the four prefixes
directly and places the extra word at bit 42.

Three operations suffice. A breadth-first search gives a script of at
most eight operations for each of the 256 maps. Lean checks the whole
table and the transitions separately.

| Operation | Table | Ticks | Displacement left |
|---|---|---:|---:|
| T | 1230 | 30 | 12 |
| S | 3102 | 380 | 132 |
| M | 1013 | 224 | 72 |

T prepends a twelve-cell block and consumes ten triples 011. S runs
four such crossings, then 50 pulses, then seven crossings. M runs 44
pulses followed by six crossings. The added pulse sequences are given
in `watch_duet.SEGMENTS`. The controller is reconstructed from right
to left using the inverse local equation. The pulse sequences are
stored in the initial row. The physical replay iterates Rule 30 itself.

For the finite run let T be the total duration of the moving program
including preparation. A [guarded twelve-cell return](../relay/README.md)
of `D = 2 ceil(T/3)+2` blocks places the low register at stationary
site 2 at tick `T+30D+30`. Earlier 01 reports are excluded by the
future presence of the whole twelve-cell prefix. Ordinary accumulator
test times follow from that arrival. On rejection there is a proof of
permanent silence.

`watch_duet.patch` returns the left endpoint and the entire finite
patch. To its left extend outward with `watch_program.WALL`, and to its
right use zeros. `--aligned` optionally expands each M into five M
operations, which have the same net action. This fixes the absolute
left phase as well.

The cyclic run uses the [inverse strip closure](../relay_cycle/README.md)
for all three commands. The proof gives a uniform period bound for any
fixed script with positive displacement. For an identity-only cycle,
four successive T commands implement a moving identity. There is no
stationary exit in the cyclic theorem. The commands are encoded in
advance, and the controlled state has four possible values. An unbounded
data-dependent interpreter remains open.

## Lean sources

Import `Rule30.WatchDuetAligned`. The main namespace is
`Rule30.Watched.Control.Motion.Duet`.

* `Motion.journey`, `Motion.sound` and `Motion.Loop.fixed` cover the
  moving controller, the low-prefix checker and periodic closure.
* `correct`, `all`, `small` and `compiled` prove the physical generators
  and the compiler.
* `prime`, `sites`, `write_both`, `encoded`, `preserved` and `aligned`
  prove literal loading, every intermediate read, simultaneous
  independent outputs and both fixed-tail conventions.
* `timing` and `accepts_literal` give exact first report or permanent
  silence, including arbitrary stationary continuations.
* `checkpoint`, `recurring`, `tails` and `feedback` cover all rounds of
  the cyclic controller. `finite`, `lasting` and `recurrent` prove the
  single-cell diagnostics.
