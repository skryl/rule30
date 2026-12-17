# Three successive writes and a live cyclic tag branch

A stationary Holly packet now writes three digits at successive contacts.
The third is a Boolean function of the **two writes that actually
arrived**. All three return as the next scan's command bits. In one
ordinary cyclic tag program the third digit then passes through two
deletions and selects whether to append 101.

## What the cells do

A turn lasts 69,537 ticks. The packet bits a, b, c appear at sites 4
(inverted), 6, 7 at its start. The western program supplies a mode m,
a four-bit truth table F, and three independently chosen literals u, v, w.
The outputs are

```text
A = (m AND a) XOR b XOR u
B = c XOR v
C = F(A, B) XOR w
```

The truth table uses bit 2A+B. Each turn has the same layout for all
16 tables. In the 551 commands following the three input slots, changing
the literals changes only bit 14 of commands 73, 230, 387, numbered from
zero. The [incoming pulses](../../hidden_tile/holly_tally/README.md) and the resulting
writes occupy different cells.

| Signal | Tick | Site |
| --- | ---: | ---: |
| a | 60,242 | 4,289 |
| b | 61,269 | 3,815 |
| c | 62,296 | 3,341 |
| u | 63,323 | 2,863 |
| A | 64,348 | 2,402 |
| v | 65,364 | 1,921 |
| B | 66,389 | 1,460 |
| w | 67,405 | 979 |
| C | 68,430 | 518 |

Every read is the high bit of a [full 19-bit command](../radix_commands/README.md)
with value 104507 or 366651. A one-cell change to A preserves the
second literal and write. A change to B preserves A. The third gate
takes either replacement as its input. One may force any pair A,B
and leave C to the gate, or change all three outputs. Setting only
the three literals can also generate any chosen triple. The proofs
recover the complete western continuation and the next three commands
in each case.

## A cyclic tag example

Use appendants 101, empty, empty in order. The productive turn has
m = 1 and F = 4, so C = A AND NOT B. Both deletions have m = 0 and
F = 0. All three incoming literals remain zero throughout. The operations
repeat, independent of input. The live packet supplies the data.

| Initial tape | First move | Second | Third | First alarm |
| --- | --- | --- | --- | --- |
| 1 | 101 | 01 | 1 | Never |
| 001 | 01 | 1 | empty | 209,576 |
| 011 | 11 | 1 | empty | 209,576 |
| empty | empty | empty | empty | 965 |

The physical packet pads each word on the right with zeros. The
ordinary cyclic tag simulation is proved on these four initial words.
On each productive turn the C written at site 518 controls a chain of
actual commands and writes.

```text
turn k       C at 518
turn k + 1   third command at 3341  →  second write at 1460
turn k + 2   second command at 3815 →  first write at 2402
turn k + 3   first command at 4289  →  append 101 or leave empty
```

The chain remains valid after either or both earlier writes have been
replaced. It also holds after setting C directly. On input 1 this
repeats for arbitrarily many productive turns on one unmodified row.

## Ordinary runs differing at just one site

Start the experiment at one of the indicated contacts on turn 3m of
the quiet input 1. For each contact there is a pair of ordinary rows
with the same periodic exteriors and all but one site equal. One
continues quietly. The changed row triggers the first alarm below and
another every 69,537 ticks thereafter.

| Site changed | Change | First alarm turn in original clock | First tick from new start |
| --- | --- | --- | ---: |
| a | 1 → 0 | 3m + 1 | 10,260 |
| u | 0 → 1 | 3m + 1 | 7,179 |
| A | 1 → 0 | 3m + 1 | 6,154 |
| v | 0 → 1 | 3m + 3 | 144,212 |
| B | 0 → 1 | 3m + 3 | 143,187 |
| w | 0 → 1 | 3m + 2 | 72,634 |
| C | 1 → 0 | 3m + 2 | 71,609 |

Changing A or B clears the newly calculated C. Changing A leaves
the empty word immediately. Changing B gives 11, which needs both
deletions. Changing C alone leaves 1. The first contact also gives
a separate ordinary CTS simulation on the one-letter inputs 0 and 1.
Their rows differ only at site 4,289. The first move takes 9,295
ticks from that contact. Input 0 halts and input 1 cycles forever.

These dates hold for the fixed Holly spatial detector and the fixed
18,080-tick word at site −850. The proofs include windows overlapping
the first station return. The one-site experiments compare different
initial rows, each sampled at its own indicated time. The statements
do not put the seven sites on one common starting row.

## Checks and limits

```sh
lake build Rule30.DoubleTapePentRadixTripleExample
make orbit_fast preload_fast
python3 -m research double_tape_pent_radix_triple 1 7 --scan
python3 -m research double_tape_pent_radix_triple 1 4 --scan --flip 0 6
RADIX_TRIPLE_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_triple.py
```

The first run follows the repeating productive chain. The diagnostic
flip changes B on turn zero. The replay checks the command writers,
western command tapes, incoming literals, packet paths, writes and
station readings. The extended tests also sample the whole vertical
column on unedited pairs of input cones.

Under `Rule30.HiddenTile.Holly.Home.Radix.Triple`, the main proof
entries are `Ready.feedback`, `Ready.gate`, `Ready.independent`,
`Tag.domain`, `Tag.Loaded.branch`, `Tag.Loaded.writes`, `Tag.returns`,
`Tag.gate`, `Tag.Live.chain`, `Tag.Port.experiment` and
`Tag.Head.experiment`. Every eventually periodic program admits fixed
periodic exteriors shared by its packet inputs. Changing the program
may change those exteriors.

The stationary store still holds three bits. This realizes live feedback
through successive independent contacts on a bounded queue. No result
here extends the stationary store to arbitrary tape length.
