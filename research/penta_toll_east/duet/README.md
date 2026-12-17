# Two adjacent eastern sites can write the stationary Toll head

[Duet](../../../Rule30/PentaTollEastDuetTurn.lean) gives each physical turn a
second admission eight ticks after the first. A local guard makes the
two returned bits direct copies from adjacent sites in one raw row.
The guard is a sufficient condition. No process has to check it or
drive either site at runtime.

## The two laws

Count ticks from the start of an enabled 69,537-tick Toll turn.
The new packet occupies sites 0 through 7.

| Head at tick 69,537 | Every incoming row | When sites 170 and 171 differ at tick 69,108 |
|---|---|---|
| Site 5 | Site 168 at tick 69,108 | Site 168 at tick 69,108 |
| Site 4 | Complement of site 165 at tick 69,116 | Site 169 at tick 69,108 |

The packet number is the site-5 bit plus twice the site-4 bit.
All four guarded two-bit patterns occur in the unedited replays.
Sites 168 and 169 can both be high, both low or different. The guard
can be `01` or `10`. There is no constraint on sites 172 and higher.

[Duet.listening](../../../Rule30/PentaTollEastDuetStream.lean) proves both laws
at any enabled turn on a single ordinary Rule 30 orbit. It allows
[Quartet](../quartet/README.md), [binary](../overview/README.md)
and ordinary Toll cards between admissions. The
[card interface](../../../Rule30/PentaTollEastDuetWire.lean) also accepts any
future turn with a proved state change and the same fixed consumption.
[Duet.built](../../../Rule30/PentaTollEastDuetPeriod.lean) gives fixed periodic
tails for ultimately repeating programs and any finite eastern input.

## The physical path

1. The front is reset to packet 2 at tick 10,205 independently of
   the starting packet. This resets the designated register. Other
   cells of the orbit can still depend on the initial data.
2. The standard length-5,752 lane loads a 426-site face at sites
   −260 through 165 at tick 69,106, followed by `01` at 166 and 167.
3. The [local calculation](../../../Rule30/PentaTollEastDuetPin.lean) leaves
   sites 168 through 173 unrestricted at tick 69,108. All 64 words
   are covered. The eight ticks through the second admission keep
   a protected 416-site prefix determined by the two admitted bits.
   When sites 170 and 171 differ, the later admission equals the
   complement of site 169 at the first admission.
4. Another 304 ticks expose one of four 24-site messages. All branches
   share the same western pair trace. One landing sequence, 22577 followed
   by eight copies of 140453, writes the result at the original head.

## Unedited return examples

The [replay](penta_toll_east_duet.py) uses the same western controls
in every example. A fixed finite eastern word starts at site 8. Each
row of this table holds that word constant while changing only the
initial packet 0, 1, 2 or 3. The two logical bits are sites 5 and 4 of
that packet. Changing the packet can change additional physical sites
of the codeword as well.

| Example | Eastern word in increasing site order | Returned packet for inputs 0, 1, 2, 3 |
|---|---|---|
| Identity | `000111111010011111000` | 0, 1, 2, 3 |
| Swap the bits | `00000000000011101` | 0, 2, 1, 3 |
| XOR into site 4 | `111000001010001111001` | 0, 3, 2, 1 |
| XOR into site 5 | `110111010101100001001` | 0, 1, 3, 2 |

```sh
python -m research penta_toll_east_duet identity
python -m research penta_toll_east_duet swap
python -m research penta_toll_east_duet xor4
python -m research penta_toll_east_duet xor5
python -m research penta_toll_east_duet double --turns 2
python -m research penta_toll_east_duet guard --compare
python -m unittest discover -s tests -p test_penta_toll_east_duet.py -v
```

The first four commands need no flips. The comparison command adds
diagnostic interventions at the first admission. On the guarded all-low
pair, flipping either or both sites changes exactly the corresponding
returned bit or bits. Flipping only site 165 at the later admission
changes only site 4.

## Two successive four-way returns

With the single shared patch `10100000101111010100011101`, all four
logical input words stay distinct on both returns. Only the starting
packet varies. The two turns use identical commands.

| Starting packet | Tick 69,537 | Tick 139,074 |
|---|---|---|
| 0 | 0 | 0 |
| 1 | 2 | 1 |
| 2 | 1 | 3 |
| 3 | 3 | 2 |

Both intermediate head sites can affect the second result. In a separate
diagnostic on input 0, flipping only site 4 at tick 69,537 changes the
second packet to 2. Flipping only site 5 gives packet 1 instead. A
single-site flip can break the packet encoding. Replacing the entire
intermediate packet by a legal 0, 1, 2 or 3 while holding all exterior
cells fixed gives second packets 0, 3, 0 and 2. The eastern exterior
thus matters alongside the head. The table tracks four complete
histories, without asserting that the packet alone determines the future.

The return permutations are finite replay witnesses. Their raw-to-head
transfer law is proved in Lean. A fixed patch need not repeat the same
function on a later turn. For example, with the identity patch and
packet 0, the first two returns are packets 0 and 2. These results leave
open the construction of a reliable unbounded delay line and a physical
halt signal for a cyclic tag system.
