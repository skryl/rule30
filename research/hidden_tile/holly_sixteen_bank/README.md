# Five cyclic tag appendants and a one-bit counter

A fixed Rule 30 site now displays a counter that can be incremented, decremented or held. The counter is one bit. If an increment at one or a decrement at zero would leave its range, the queue empties and interrupts a second fixed site. All the reads, writes and signaling happen on one unedited Rule 30 orbit.

The program may contain any finite nonempty sequence of the five appendants below. Each appendant is preceded by two empty appendants. The resulting cyclic tag program repeats from its beginning. For each program Lean proves that one pair of periodic exteriors serves the same ten tapes as the [three-appendant machine](../holly_sixteen_tag/README.md). Longer programs require different controls. There are still only ten possible tapes. An unbounded queue and universality remain open.

## The instruction set

A tag step consumes the first bit and appends its current word only on a one. The two intervening empty appendants leave four possible tapes when a selected instruction arrives. Every entry in the table is a whole tape immediately after that instruction.

| Selected appendant | 23-site command | Empty | 011 | 1 | 11 |
| --- | ---: | --- | --- | --- | --- |
| ε | 1,089,882 | ε | 11 | ε | 1 |
| 1 | 1,358,028 | ε | 11 | 1 | 11 |
| 11 | 5,042,842 | ε | 11 | 11 | 111 |
| 011 | 612,993 | ε | 11 | 011 | 1011 |
| 1011 | 3,659,992 | ε | 11 | 1011 | 11011 |

The head is live data. A zero suppresses even the longest write. A one triggers it while retaining whatever survived the pop. The selected command is part of the common western control, which is independent of the input. [The finite chart](../../../Rule30/HiddenTileHollySixteenTenTagBank.lean) verifies all twenty cases. [The gate](../../../Rule30/HiddenTileHollySixteenTenTagGate.lean) restores the stationary register and the upcoming control.

## Using the queue as a counter

A source step takes 13,263 ticks. Three steps make one request. Number requests from zero. Immediately before request `n`, at source step `3n + 2`, the live words `1` and `11` represent zero and one. Site **+3** displays the counter at tick `13,263 (3n + 2) + 14` for every valid prefix.

| Request | Appendant | From zero | From one |
| --- | --- | --- | --- |
| Increment | 1011 | One | Overflow |
| Hold | 011 | Zero | One |
| Decrement | 11 | Underflow | Zero |

The input `011` initializes zero. The input `1011` initializes one. An increment followed by a decrement corresponds to the cyclic appendants `ε, ε, 1011, ε, ε, 11`. Starting at zero gives

```text
011 → 11 → 1 → 1011 → 011 → 11 → 111 → 11 → 1 → 1011 → …
```

Starting at one gives

```text
1011 → 011 → 11 → 11011 → 1011 → 011 → 11 → 1 → ε → …
```

The second trace shows why overflow stops the machine. The old one survives the new four-bit write, creating a five-bit tape. Two ordinary pops then expose a zero. That zero blocks the next write, so the remaining ones drain.

If the first invalid request is number `n`, the first empty source step is `3n + 5` on underflow and `3n + 8` on overflow. Site **−749** loses its scheduled high at offset 1,343 of that step and every step thereafter. A fixed 4,096-tick vertical word appears at offset 653 of precisely those empty steps. No sampling clock or instruction decoder is needed to recognize this word.

## A selectable delay with a data-dependent alarm

Choose any nonnegative integer `n`. Repeat a program of `n` holds, one increment and one decrement.

- The zero input continues forever. Its complete sensor trace has period `39,789 (n + 2)`.
- The one input first loses a high at tick **39,789 n + 107,447**.
- Every earlier tick at −749 is identical on the two inputs. Later differences are exactly the missing highs at 13,263-tick intervals.

This gives arbitrarily late input-dependent alarms across a family of programs. The program sets the delay. The input decides whether the alarm occurs. It is a bounded counter, with no external edits and no external tally used by the physical detector.

## Verification

[Stream](../../../Rule30/HiddenTileHollySixteenTenTagStream.lean) handles an arbitrary command stream. [StreamAlarm](../../../Rule30/HiddenTileHollySixteenTenTagStreamAlarm.lean) proves direct tape readout and the alarm at every step. [Script](../../../Rule30/HiddenTileHollySixteenTenTagScript.lean) proves the cyclic source correspondence and common periodic exteriors for finite repeating scripts. [Counter](../../../Rule30/HiddenTileHollySixteenTenTagCounter.lean), [Decision](../../../Rule30/HiddenTileHollySixteenTenTagDecision.lean) and [Delay](../../../Rule30/HiddenTileHollySixteenTenTagDelay.lean) prove the counter bit, failure times, detector equivalence and the two-input delay family.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_bank --full
python -m research hidden_tile_holly_sixteen_bank --counter='=+-' --turns 12 --full
python -m research hidden_tile_holly_sixteen_bank --script _ 1 11 011 1011
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_bank.py
```

The replay checks all five data and occupancy taps and the four-cell register at every step. With `--full` it searches every tick for the unclocked word. The counter display uses a dot when the active tape is outside the two valid counter words.
