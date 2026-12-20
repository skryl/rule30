# Two live bits with all 256 updates

One register has four states, written as the pair `BH`. An instruction
can replace **both bits at once with any two Boolean functions of
their old values**. The pair is ready for another instruction at the
same delay for every input and every table. Two neighboring cells give
a direct reading of both bits at each boundary.

This is finite control. Arbitrary finite programs can reuse both
register bits. The instruction stream is fixed at initialization.
Maintaining an unbounded store through such updates and reaching a
physical halt detector are separate requirements for universality.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair --pair 01 0321 swap 2301
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_pair.py'
```

Write the four next states as base-four digits. Their positions are the
inputs `00`, `01`, `10`, `11`, in that order. For example `0132`
keeps B and replaces H with H XOR B. The default program changes the
pair on every step.

| Completed instruction | Table | BH | Tick | Sites for B and H |
|---|---|---|---:|---|
| Initial | | 10 | 70 | −40, −41 |
| xor-h | 0132 | 11 | 574 | −283, −284 |
| xor-b | 0321 | 01 | 1078 | −526, −527 |
| swap | 0213 | 10 | 1582 | −769, −770 |
| and-b | 0103 | 00 | 2086 | −1012, −1013 |
| flip-b | 2301 | 10 | 2590 | −1255, −1256 |
| or-h | 0133 | 11 | 3094 | −1498, −1499 |
| clear-b | 0101 | 01 | 3598 | −1741, −1742 |
| flip-h | 1032 | 00 | 4102 | −1984, −1985 |

Only two cells choose the initial pair. B is at site −18 and H at
site −9. All other sites are identical for the four inputs to a
given program. All programs have zero east and one west period of
twenty sites, in the same phase. The tests cover every table on all
four inputs, then exercise longer compositions. The forward runner
takes a row and the requested number of samples. It never sees the
table sequence or an expected answer.

## How four markers become a register

Ray `n` denotes the site `t−n` at tick `t`. The four states use
[the field adder's four markers](TWENTY_THREE_FIELD.md) with a new
assignment to the bits.

| BH | Field token | Chronological boundary trits |
|---|---:|---|
| 00 | 2 | `20020201222` |
| 01 | 1 | `200212200020` |
| 10 | 3 | `202121212` |
| 11 | 0 | `12202122` |

The ordinary 16-ray field header supplies H. An additional eight
rays have word `0xbb + 4B`, low bit first. Two ticks of known drive
`21` precede six 14-ray records A. These records produce five
twelve-tick pulses. At tick 62 and ray 108 the marker encodes both
inputs.

Every elementary command consists of a 13-ray front and five records
A. After eight ticks the records are ready. They take 48 more ticks.
Each command restores its entire unread suffix and produces one of
the four markers at the new boundary, 83 rays farther west.

| Symbol | Table | Front word | Eight trits before the five records |
|---|---|---|---|
| R | 0123 | `0x47f` | `02012201` |
| T | 1302 | `0xb8c` | `12122201` |
| C | 2013 | `0x1ff6` | `20000121` |
| M | 1323 | `0x14f` | `00212220` |

T cycles all four states and C cycles three of them. M sends two
distinct states to the same state. The compiler enumerates all words
of length eight over T, C and M and retains a witness for each of the
256 table choices. The Lean kernel checks the complete witness array.
No simulation outcomes enter this table search.

R preserves both bits and exposes them simultaneously after eight
ticks, on rays `n+2` and `n+3`. An instruction starts with R and
executes eight more commands. A final R supplies the last observation.
The elapsed time and ray displacement per instruction are therefore
504 and 747. After any prefix of length j, read just

```
tick        70 + 504j
site B     −40 − 243j
site H     −41 − 243j
```

These are observations on an untouched orbit. No read is needed to
continue. The two cells are guaranteed to show the answer. Their
values alone have not been proved sufficient to restart a run after
arbitrary intervention.

The encoder works backward through the known boundary histories to
prepare the unread material for each later step. This preparation
depends on the instructions alone. It does not evaluate the current
register. See also the [mixed arithmetic program](TWENTY_THREE_DECISION.md)
for the one-bit and counter interfaces.

## Lean map

The module prefix is
`Rule30.BobbinRelayRailTwentyThreeParallelFieldPair`. The namespace
ends in `Field.Pair`.

| Suffix | Results |
|---|---|
| Base, `Path` | Local transitions from all four input states and the initial launcher |
| `Run` | `Gate.run`, `start`, `pins` for exact re-entry, arbitrary suffix and independent input sites |
| `Read` | `observe` exposes both bits at the same tick |
| `Compile` | `checked`, `correct` and `length` cover all 256 tables in eight generators |
| `Program` | `advance`, `execute`, `here` and `output` for arbitrary program prefixes |
| `Stock` | `fixed`, `independent` and `raw` for the common periodic exteriors and physical site equations |
