# All four-state automata on the same clock

Take a deterministic machine with at most four states, an initial state,
a transition table for each input letter and a set of accepting states.
Give it a finite word. The Rule 30 encoder places **one action per
letter**, followed by one acceptance test, into a finite patch. Both
backgrounds are fixed. It never evaluates the machine to choose the
actions. Each letter takes 3,040 ticks and moves the two active cells
1,056 sites left.

This is an alternative to the [shorter two-bit programs](../../watch/duet/README.md)
and [selected-read circuit](../live_feedback/README.md). It combines a uniform
schedule, literal starting cells, and an optional stationary detector.
The two-bit state is reused. This theorem places no bound on the length
of the word, but the input gets compiled in advance. It does not supply
an unbounded work tape.

## Run it

```sh
make orbit_fast duet_search
python3 -m research duet_clock 86 3A --initial 3
python3 -m research duet_clock --word 00101
python3 -m research duet_clock --word 00100
python3 -m research duet_clock --verify
./duet_search 772269325926367 976228571394015 1076414902552953
```

Number the state q + 2r. For `86` the next q is AND(q,r) and the next
r is XOR(q,r). For `3A` they are NOT r and q. At state 3 the two
instructions give 1 and then 3. Four digits give the same commands
in table form, `0221` and `1302`.

The word example searches for the first occurrence of `101`. States
0, 1 and 2 remember how many characters of the pattern match the
end of the input so far. State 3 remembers a complete match forever.
Input 0 uses table `0203`, input 1 uses `1133`. The final table `0001`
returns the acceptance bit in q.

| Tick | Action just completed | Sites q and r | State on 00101 | State on 00100 |
| ---: | --- | --- | ---: | ---: |
| 150 | Load | 6340, 6372 | 0 | 0 |
| 3190 | 0 | 5284, 5316 | 0 | 0 |
| 6230 | 0 | 4228, 4260 | 0 | 0 |
| 9270 | 1 | 3172, 3204 | 1 | 1 |
| 12310 | 0 | 2116, 2148 | 2 | 2 |
| 15350 | Last letter | 1060, 1092 | 3 | 0 |
| 18390 | Accept? | 4, 36 | 1 | 0 |

These are literal sites in the timed version. For a list of n actions
including the final test, let o = 60 + 1056n. The two initial bits are at
o+2 and o+25. At t = 150 + 3040j, the cells at 1056(n−j)+4 and
1056(n−j)+36 hold the state after j actions. The Python replay uses
the exact required light cone. `seed(..., full=True)` constructs the
entire patch between the period-155 and blank tails.

## One clock, three keys

The same 42-cell codes occur at the end of every key. First cross four
12-cell blocks, then use 50 control pulses, then cross seven more
blocks. All three keys take 380 ticks and move 132 sites. The pulse
bits are stored by the inverse compiler in the initial left side.

| Key | Next states for 0, 1, 2, 3 | 50 pulses, low bit first |
| --- | --- | ---: |
| S | 3102 | 772269325926367 |
| X | 1023 | 976228571394015 |
| F | 2302 | 1076414902552953 |

`./duet_search --search` screens legal pulse strings with eight
64-bit lanes using the host SIMD instructions. It prints a first
candidate for each observed map of rank at least three. The word
search uses two truncated suffixes per input and can return false
positives. The Lean proofs of the chosen keys cover **every** suffix.
The compiler enumerates products of exactly k keys. For k = 1 through
8 the number of different maps is 3, 9, 25, 64, 127, 196, 240, 256.
At eight keys even the identity can use the same clock as every other
instruction. `--verify` separately replays all 256 × 4 physical cases.

## Stationary detector

A second construction keeps the same relative geometry and shifts
the computation right to make room for a guard. Write T = 150 + 3040n
and D = 2 ceil(T/3) + 2. Add 12D to every site above. After all
actions, an even number of crossings returns q to the stationary
machine. If q is one, sites 0 and 1 show `01` for the first time at
T + 30D + 31. If q is zero, they stay silent forever. One can also
supply [more commands](../../watch/store/README.md) upon arrival.

## Formal statements

Import `Rule30.DuetDirect`. The namespace is
`Rule30.Watched.Control.Motion.Duet.Sync`.

* `sound_key` handles all three keys on any valid input. `all` and
  `eight` check the table and its exact fixed length.
* `cycle` and `started` compose an arbitrary list of transitions.
  `initial`, `reads`, `same_left`, `same_right` and `step_pair` give
  the timed coordinates, fixed phases and simultaneous gates.
* `trace` identifies the result with the usual left-to-right DFA fold.
  `timed` gives the result at site 4. `decides` proves first detection
  or permanent silence for the guarded version. `left` and `right`
  give the fixed backgrounds for that version.
* The alphabet and transition functions are parameters to the Lean
  theorem. For an executable encoder use a finite alphabet with its
  finite table. Letters determine fixed pieces of the command sequence.
  The initial physical row is compiled from that sequence as a whole.
