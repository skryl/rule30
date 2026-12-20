# Four raw bits and 65,536 Boolean functions

A [single-copy binary address](ADDRESS.md) now launches a pulse count for any number of inputs. A programmed receiver uses a common tick and site for every three-bit table.

See also the [variable-width selector](SELECTOR.md), which stores each table entry at one raw site and repeats the address bits.

[Edit a four-input truth table](https://rule30.computer/#circuits?demo=programs&mode=lookup&word=6996&state=7)

A fixed 16-cell patch in Rule 30 exposes every Boolean function of four
bits. Change only the four indicated physical cells to supply a new
input. To choose a function, change which cell and tick you read.
Once selected, that tap repeats the answer every 16 ticks, moving
16 sites to the left per cycle.

## Input and output

The sites below run from 0 to 15 in increasing order. All cells outside
the patch are zero.

```text
110AB0110C1101D1
```

A, B, C and D occupy sites 3, 4, 9 and 14. The truth-table index is
A + 2B + 4C + 8D. A 16-bit mask stores the required output at each
index. For example, 0x6996 is odd parity of the four inputs.

```sh
python -m research lookup --table 0x6996
```

This finds tap 4915 at phase 10. Sample physical site −546975 on tick
551890. It is 1 precisely when an odd number of inputs are 1. The next
sample is site −546991 on tick 551906. To read at a fixed site instead,
shift the whole initial patch 546975 sites to the right and sample site
zero on tick 551890.

For any truth table, the search returns a tap j below 34861 and a phase
d below 16. For every integer n ≥ 0, sample site j − t at tick
t = 551880 + d + 16n. This schedule depends only on the function.

## How the result arises

Call the cell at site j − t on tick t column j. One step in this frame
obeys

```text
next[j] = current[j−2] XOR (current[j−1] OR current[j]).
```

1. By tick 520 the first 401 columns of all sixteen input cases have
   settled onto different phases of one 16-tick cycle. Each input case
   is a literal four-bit variation of the same patch. The search found
   these placements using the clock taps at 3, 8, 29 and 400.
2. In the reference cycle each guard column from 400 through 34859 goes
   high at least once every 16 ticks. When column j−1 is high, the next
   value of j is independent of its old value. An additional 16 ticks
   therefore suffice to synchronize one more column. The uniform bound
   is 520 + 16 × (34861 − 401) = 551880 ticks.
3. A column's 16 values across a cycle give the answers for all inputs,
   up to a fixed permutation of the input order. Waiting d ticks rotates
   that pattern. The certificate records 4116 columns whose rotations
   cover all 65536 truth tables. The proof checks this union with bit
   masks.

All functions are accessible on the same orbit. Different answers can
use different phases. The function selector is an external choice of
space and time. A separate construction is needed to route answers into
arbitrary later gates.

## Reproduce the search and independent replay

```sh
c++ -O3 -std=c++17 native/lookup_fast.cpp -o lookup_fast
./lookup_fast search auto
./lookup_fast replay auto
python -m unittest discover -s tests -p 'test_lookup.py'
```

The runner selects AVX-512, AVX2 or scalar execution at runtime. Use
`scalar` in place of `auto` to force the portable path. The search checks
16-bit patches with a fixed leftmost 1 and four independently variable
sites. Replay evolves every tick of every input until the full prefix
has repeated once and counts the truth tables observed. The packed
prefix is an exact region of the infinite system, since its inputs can
only come from the left or the same column.

[lookup.py](lookup.py) instead derives the repeating columns directly
after synchronization. To regenerate the proof data, run
`python -m research lookup --generate Rule30/LookupData.lean`.

## Lean proof

- [LookupRun](../../../Rule30/LookupRun.lean) proves the literal layout, 16-phase
  synchronization, periodic reference rows and convergence of the full
  prefix.
- [LookupCover](../../../Rule30/LookupCover.lean) uses kernel reduction to verify
  all 65536 truth-table bits against [generated data](../../../Rule30/LookupData.lean).
- [Lookup](../../../Rule30/Lookup.lean) extracts actual taps and phases.
  Theorem `lookup` is the statement for every later cycle.
  Theorem `stationary` moves the seed for one fixed-site read at a known
  tick. It does not promise silence at any preceding tick.
