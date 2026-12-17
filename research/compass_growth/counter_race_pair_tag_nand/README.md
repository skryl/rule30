# Two independent data bits and a returning cyclic tag pair

The same **eight stationary sites, 4 through 11**, detect the first
empty command of an ordinary cyclic tag computation. Check every
Rule 30 tick from zero. At the station a raw NAND combines two
independently prepared input bits. Both one-bit settings leading
to a halt consume their own writes. On the live setting, a
generated pair returns to the same receiver indefinitely.

The table is **(0, 11, ε)**. Inputs consist of 26(n+1) copies of
**001**, followed by **xy**, for any natural n and any two data bits
x and y. All four inputs have the same length and the same encoding
interval at each n. Every negative site depends only on n and x.
Every nonnegative site depends only on n and y. The two installers
never need to compute a joint answer.

## The three alarms

Let T = 286(n+1)+9. The first alarm in the table is an OR of
three tests performed on **every** tick.

* Have the last three readings at site 4 all been high?
* On the preceding tick, was the word at 5 through 10 equal to 111011?
* On the current tick, is the word at 6 through 11 equal to 010000?

The memory consists of the previous two site-4 bits and one flag for
the preceding word, all initially low. Read simultaneous words from
west to east. Neither the phase nor T enters this alarm.

| xy | First empty command and first eight-site alarm | First 111 ending at site 4 over time | First 0011 at −2 through 1 |
|---|---:|---:|---:|
| 00 | T+2 | T+13 | T+17 |
| 01 | T+13 | T+13 | T+17 |
| 10 | T+11 | T+24 | T+28 |
| 11 | never | never | never |

The single-column and four-cell reports agree with empty-tape
halting. Their latencies vary. In particular, 00 and 01 give the
same later reports although their tapes empty on different
commands. The eight-site test distinguishes these cases exactly.

## What is read and rewritten

Issue commands at 9+11r, 10+11r and 11+11r for r starting at zero.
All three commands pop one item, appending the selected word only
on a one. The command phase advances even on a zero.

| Phase | Head read on a nonempty tape | Appendant on one |
|---|---|---|
| 0 | site 8 | 0 |
| 1 | complement of site 10 if 6 is high, otherwise site 8 | 11 |
| 2 | complement of site 8 | ε |

The prefix reads 001 with no appends. Starting at T, the active
tapes are as follows. A dash denotes a command after halting.

| Time | 00 | 01 | 10 | 11 |
|---|---|---|---|---|
| T | 00 | 01 | 10 | 11 |
| T+1 | 0 | 1 | 00 | 10 |
| T+2 | empty | 11 | 0 | 011 |
| T+11 | — | 1 | empty | 11 |
| T+12 | — | 0 | — | 10 |
| T+13 | — | empty | — | 011 |

At T site 8 is x and the OR of sites 10 and 11 is y. At T+1 the
three sites 8, 9 and 10 have values **0, ¬x, ¬y**. The original
second bit is read at complemented site 10. A generated zero from
the first command waits behind it at site 9 when x is high. The
next Rule 30 update leaves x at 8 and **NAND(x,y)** at 9. On the
live branch the new pair waits behind the older zero. The zero
is consumed and the complete 11 pair returns eleven ticks after T.

On 01 the generated pair occupies the whole tape at T+2. Its two
ones are consumed at T+2 and T+11. At the latter command the
three sites 7, 8 and 9 read 110. The update writes a zero at 8.
The next phase reads precisely that cell. Replacing only the head
at T+11 by a bit v writes ¬v at 8 on the next tick and the read
returns that same value. The proof uses a seven-cell moving prefix
to establish these raw values with arbitrary exterior beyond
the stationary invariant.

[Three small lookup tables](../../../Rule30/CompassGrowthCounterRacePairTagNandDecode.lean)
also recover the **whole active tape** from T through the first
empty command or forever. They use the command phase, sites 6
through 11 and, on phase 2, sites 6 and 10 from one tick earlier.
There is no prior decoded tape argument. No lookup table enters
the detector or the cellular automaton.

## Single-site interventions on separate copies

**Change a generated pair.** For any j ≥ 0 let U = T+11j on the
11 orbit. Lower site 8 alone. For j ≥ 1 this item belongs to the
pair just produced on the preceding lap. The second item and
every other site are unchanged. The resulting commands follow
the full 01 sequence above, making two writes before emptying.
The first eight-site alarm from initialization is U+13. The
site-4 triple and the four-cell event after the change occur
at U+13 and U+17.

**Raise the second item.** On 10 at T raise either site 10 or
site 11. The head stays one and the cycle continues forever.
The same first-item change is possible on every subsequent lap.
The proof for the eight-site alarm includes all the ticks before
and between the two changes, even if both changes are at T.

## Construction and limits

Use the western period-143 exterior and blank eastern exterior
of [PairTag](../counter_race_pair_tag/README.md). The common
interval is

    6 − 143·(64(n+2)+1) ≤ i < 16 + 143·(n+2).

The 10 row is the earlier PairTag singleton. Set the eastern bit
at 14+143(n+1) to y. A left-permutive inverse on the west sets
the first data head to x at T. The proof checks that varying y
leaves this entire inverse strip unchanged. Conversely, varying
x can change many initial western cells, but the two resulting
rows at T differ **only at site 8**. The Python installer constructs
the two strips separately from n and the corresponding single bit.

[Octet](../../forward_loom/octet_gates/README.md) combines operands arriving
50 ticks apart. Here the two complemented wires meet on the same
tick and a fixed receiver can continue to process generated pairs.
[Sound Clash](../../compass_bell_seven_sound/clash/README.md) distinguishes
unbounded populations. The present inputs have a rigid prefix and
only two free bits. At most three symbols remain active after
the approach. These results do not provide arbitrary tag tapes,
an unbounded writable queue, or a universality proof.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagNandResult
python3 -m research compass_growth_counter_race_pair_tag_nand 0 01
python3 -m research compass_growth_counter_race_pair_tag_nand 0 11 --laps 100
python3 -m research compass_growth_counter_race_pair_tag_nand 0 11 --drop 100
python3 -m research compass_growth_counter_race_pair_tag_nand 0 10 --raise-y 11 --drop 5
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_nand.py'
```

The replay records all raw readings on an exact Rule 30 cone
before checking them against the ordinary table. The proofs
cover the infinite future and all n and lap counts. The
[entry point](../../../Rule30/CompassGrowthCounterRacePairTagNandResult.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Nand`.

| Theorems | Result |
|---|---|
| `uniform`, `encoded`, `split_input`, `one_pin`, `one_head`, `contact` | Independent inputs and the raw NAND |
| `At.head`, `At.advance`, `sim`, `result`, `exact_time` | Step-by-step ordinary simulation and halting |
| `short`, `delay`, `busy`, `exact_empty`, `empty_dates` | Both later events and the exact first-empty timing |
| `Gate.fifo`, `active`, `last_words`, `repeats`, `laps` | Full active tape and return of both generated items |
| `Last.write`, `Drop.steps`, `insert`, `from_start`, `both` | Causal checks and the complete detector history |
