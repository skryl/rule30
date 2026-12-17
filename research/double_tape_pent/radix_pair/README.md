# Two independent generated writes on one stationary return

One fixed operation takes two physical data bits `u,v` per turn. The
packet starts with the three live bits `a,b,c`. It removes the two
oldest bits, keeps `c`, and writes two new digits in order.

```text
A = a XOR b XOR u
B = c XOR v
(a,b,c) → (c,A,B)
```

Every bit on the right has a raw physical observation. The new packet
returns to the same three sites after 69,537 ticks. Its three bits
generate three full Holly commands on the following turn. No instruction
selector changes. In the 486 commands after the input scan, the only
fields that depend on the data are bit 14 of commands 98 and 302,
numbered from zero. The operands arrive in the western program.
The evolving packet supplies the other three arguments.

## Physical contacts

| Signal | Tick within turn | Site | Role |
| --- | ---: | ---: | --- |
| a | 60,489 | 4,175 | High bit of first regenerated command |
| b | 61,815 | 3,563 | High bit of second regenerated command |
| c | 63,141 | 2,951 | High bit of third regenerated command |
| u | 64,493 | 2,323 | First incoming data bit |
| A | 65,778 | 1,742 | First write |
| v | 67,145 | 1,099 | Second incoming data bit |
| B | 68,430 | 518 | Second write |

The [three writers](../radix_commands/README.md) issue 104507
or 366651. Each of the two following stages uses an 80-command route,
a 25-command [Tally](../../hidden_tile/holly_tally/README.md) pulse, an 81-command
route and an 18-command admission gate. A 78-command return closes the
flight. The arithmetic holds on all 32 input combinations.

Changing only A leaves the pending operand v and the later write B
intact. Changing only B retains c and A. All four replacements work.
The next read includes the complete lower command installation in each
case. Even setting all four data and write contacts independently
preserves the untouched continuation. These one-cell changes test
causality. The ordinary runs need no interventions.

## Two independent data streams

For binary strings X,Y, pad with zeros. Encode their bits at index i
in four successive turns.

| Turn | u | v |
| --- | --- | --- |
| 4i | Xᵢ | Yᵢ |
| 4i + 1 | Xᵢ | 0 |
| 4i + 2 | 0 | Yᵢ |
| 4i + 3 | 0 | 0 |

Each source bit goes to its own input twice. The encoder never compares
the strings. With initial packet 010 the spatial and vertical alarms
fire **exactly at 69,537 (4i + 1) + 965 when Xᵢ = 1 and Yᵢ = 0**.
The first reports occur at the first such index. Equal streams stay
quiet. The packet returns to 010 every four turns, so later mismatches
produce their own reports. Starting instead at 111 on the same installed
stream stays quiet for all time. For X = 11 and Y = 10 the replay
reports tick 348,650.

A simpler input places the bits of X once each in u with v always
zero. On packet 010 the first alarm is at 69,537 (k + 1) + 965 exactly
when the first one in X is at k. This realizes every positive turn.
Starting at 011 on the same installed stream stays quiet.

Both results concern a fixed 18,080-tick sensor word at site −850 and
the fixed Holly spatial detector. The equivalences exclude every
spurious tick. Finite strings with zero padding give eventually periodic
operand streams. Each such stream admits common periodic exteriors
for all initial packet choices. The exteriors may depend on the stream.

## One quiet control with two sensitive positions

Repeat the data pairs 01, 10, 11, 00 from initial packet 010.
The unmodified orbit follows 010 → 011 → 101 → 100 → 010 forever.
Both writes are high on every turn 4k. The following diagnostic changes
at that turn give three distinct first alarm dates.

| Cell cleared | First alarm turn | Later alarm turns |
| --- | --- | --- |
| A | 4k + 4 | Every fourth turn thereafter |
| B | 4k + 2 | Every fourth turn thereafter |
| Both | 4k + 1 | None |

The tick on an alarm turn j is 69,537 j + 965. Flipping just u or
just v has the corresponding A or B effect. The proof accounts for
every temporal window crossing one or both edits.

## Scope and checks

This is a three-slot FIFO operation. Two new digits depend on the live
packet and independent incoming data. The lane data still come from a
prescribed stream. The device does not yet retain an unbounded queue
or supply a general cyclic tag transition.

The modules start with `Rule30.DoubleTapePentRadixPair` under
`Rule30.HiddenTile.Holly.Home.Radix.Pair`.

- `Path`, `Pin`, `Turn`, `Run` and `Edit` include `Round.changed`,
  `Ready.feedback`, `.physical`, `.independent` and `.both`.
- `Date.first_iff`, `.raw` and `.arbitrary` give every first alarm turn.
  `Compare.reset`, `.report`, `.first` and `.raw` give the two-lane result.
- `Cycle`, `Restart`, `Both` and `Example` prove `Cycle.Live.schedule`,
  `.dates` and `Cycle.experiment`.

```sh
RADIX_PAIR_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_pair.py
python3 -m research double_tape_pent_radix_pair 010 --compare 11 10 --scan
python3 -m research double_tape_pent_radix_pair 111 --compare 11 10 --scan
python3 -m research double_tape_pent_radix_pair 010 01 10 11 00 01 --flip 0 4 --scan
python3 -m research double_tape_pent_radix_pair 010 01 10 11 00 01 --flip 0 6 --scan
```

The replay reconstructs a finite cone, checks each command's remaining
western prefix, both pulse interactions, both writes, all returns and
every complete sensor window. The full tests include all sixteen
combinations of changes to the two inputs and two writes.
